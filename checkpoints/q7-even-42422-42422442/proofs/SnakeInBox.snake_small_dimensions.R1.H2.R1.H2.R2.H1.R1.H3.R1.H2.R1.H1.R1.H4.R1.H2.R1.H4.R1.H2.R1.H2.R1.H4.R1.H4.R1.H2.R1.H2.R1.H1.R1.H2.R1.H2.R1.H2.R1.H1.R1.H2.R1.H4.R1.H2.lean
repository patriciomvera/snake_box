import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s19333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83568118824984) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 129757942603884) (lf 846771849111306380) (lf 846771849111306380)) (lf 103367511432038939215052822) (lf 3375433)) (node (node (lf 900803498022609028) (lf 1008901984646594590) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 466999) (lf 118758262374436) (lf 466999) (lf 466999)) (lf 6376054863) (lf 12886081603)) (node (node (lf 86321931657349) (lf 123158188638304) (lf 86321931657349) (lf 86321931657349)) (node (lf 1614019) (lf 1044943978355015748) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 1008905279020490804)) (node (node (lf 253979) (lf 828747552983023628) (lf 253979) (lf 253979)) (lf 59928551710733) (lf 206716105818168) (lf 98965710815284))) (node (node (node (lf 2483101701) (lf 819749700650844188) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 17180983304) (lf 3691421747) (lf 3691421747)) (lf 1777753) (lf 3473751)) (node (node (lf 86321394720901) (lf 900806792127774750) (lf 86321394720901) (lf 86321394720901)) (node (lf 516123) (lf 134152767569976) (lf 516123) (lf 516123)) (lf 1585320401323098192) (lf 83568118751256)) (node (node (lf 84023517546404981246148614) (lf 963875885453852724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 56630687948871) (lf 1071984267951456326) (lf 56630687948871) (lf 56630687948871)) (lf 15906726059) (lf 5235114051)) (node (node (lf 10551960982613777399822) (lf 10403102742) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100949364644899552838074382) (lf 17248821441) (lf 123154966773836))) (node (node (node (lf 1006706695) (lf 810733700068573212) (lf 1006706695) (lf 1006706695)) (node (lf 101716973625493) (lf 1044953869933281288) (lf 101716973625493) (lf 101716973625493)) (lf 14564270233) (lf 3162467)) (node (node (lf 96217938911367) (lf 105565331488822) (lf 96217938911367) (lf 96217938911367)) (node (lf 499765) (lf 118761215164496) (lf 499765) (lf 499765)) (lf 1892581) (lf 900827138327379996)) (node (node (lf 118209782145159) (lf 8265105215404137693238) (lf 118209782145159) (lf 118209782145159)) (lf 44535120453641) (lf 7449927759) (lf 83572548010008)) (node (node (lf 125906229436549) (lf 2097307) (lf 125906229436549) (lf 125906229436549)) (lf 1728595) (lf 3211535) (lf 7379409281792660979736))) (node (node (node (lf 13356032135) (lf 1008892084881031196) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669491) (lf 129752305074196) (lf 135802102669491) (lf 135802102669491)) (lf 1663131) (lf 3187075)) (node (node (lf 10134659219) (lf 1008923975818674262) (lf 10134659219) (lf 10134659219)) (node (lf 12819226783) (lf 135255903092846) (lf 12819226783) (lf 12819226783)) (lf 15906709733) (lf 963857187447791646)) (node (node (lf 84122774184073) (lf 117653516173388) (lf 84122774184073) (lf 84122774184073)) (lf 128107668906181) (lf 16443662517) (lf 11678351504)) (node (node (lf 319497) (lf 1062940781927301158) (lf 319497) (lf 319497)) (lf 990910679371776148) (lf 3359031) (lf 963865987970154520)))) (node (node (node (node (lf 1204357) (lf 8265105198911463276568) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 81372987424776) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 135804250415303) (lf 3391821)) (node (node (lf 13624254603) (lf 810734799580200990) (lf 13624254603) (lf 13624254603)) (node (lf 3825639449) (lf 135250937036836) (lf 3825639449) (lf 3825639449)) (lf 1843423) (lf 123154966773827)) (node (node (lf 10268876933) (lf 117659421818956) (lf 10268876933) (lf 10268876933)) (node (lf 1613893) (lf 8707800059272789360708) (lf 1613893) (lf 1613893)) (lf 16577781959) (lf 12885524547)) (node (node (lf 1269899) (lf 127553751842828) (lf 1269899) (lf 1269899)) (lf 59928551661581) (lf 208914994790492) (lf 100065222426678))) (node (node (node (lf 4630683653) (lf 1008900885000749084) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 1044926382142177288) (lf 12282388627) (lf 12282388627)) (lf 48934106505241) (lf 3440987)) (node (node (lf 702640716170477700) (lf 1008893184392658974) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1548467) (lf 114362363281476) (lf 1548467) (lf 1548467)) (lf 123709890961617) (lf 1008889885857701912)) (node (node (lf 87421443301511) (lf 8265042163909842763828) (lf 87421443301511) (lf 87421443301511)) (node (lf 98531217821732469624815622) (lf 1153055658985029712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315742797) (lf 123156241842252)) (node (node (lf 999903581552459926) (lf 11007123492) (lf 999903581552459926) (lf 999903581552459926)) (lf 53331750412361) (lf 3293443) (lf 5829873772398985314328))) (node (node (node (lf 4764852231) (lf 819740899323330588) (lf 4764852231) (lf 4764852231)) (node (lf 134702322458773) (lf 140753058725896) (lf 134702322458773) (lf 134702322458773)) (lf 778323) (lf 3375473)) (node (node (lf 79724190736521) (lf 109964049088584) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953559197) (lf 135253889826896) (lf 12953559197) (lf 12953559197)) (lf 1876131) (lf 107212853329948)) (node (node (lf 7896026202252887867526) (lf 1008916280579457096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 48933166948361) (lf 909421) (lf 711654512695427100)) (node (node (lf 1026919682161262724) (lf 972867689868099620) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1761491) (lf 3162391) (lf 8264852997332330070040))) (node (node (node (lf 84122371432583) (lf 810742501530304542) (lf 84122371432583) (lf 84122371432583)) (node (lf 135802102669479) (lf 114359276273686) (lf 135802102669479) (lf 135802102669479)) (lf 794717) (lf 3416479)) (node (node (lf 14161207443) (lf 98967724064820) (lf 14161207443) (lf 14161207443)) (node (lf 141300197728441) (lf 1153012775078117412) (lf 141300197728441) (lf 141300197728441)) (lf 16443613413) (lf 12886310947)) (node (node (lf 119309428007063) (lf 738675560167014408) (lf 119309428007063) (lf 119309428007063)) (lf 128107132035209) (lf 7986667575) (lf 117659288076374)) (node (node (lf 3825508361) (lf 1071957876786708536) (lf 3825508361) (lf 3825508361)) (lf 1098999269854576788) (lf 3359035) (lf 810731500911099928)))) (node (node (node (node (lf 1597575) (lf 6715326497336932417564) (lf 1597575) (lf 1597575)) (node (lf 131404458746023) (lf 91268592222216) (lf 131404458746023) (lf 131404458746023)) (lf 118211661586583) (lf 3408207)) (node (node (lf 1155085) (lf 819741998700740638) (lf 1155085) (lf 1155085)) (node (lf 106115288719513) (lf 129753513033766) (lf 106115288719513) (lf 106115288719513)) (lf 1826975) (lf 711652308504789016)) (node (node (lf 12147990677) (lf 1008923975952891990) (lf 12147990677) (lf 12147990677)) (node (lf 11953940561512599404548) (lf 140753059217476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15638249700) (lf 123158187999299)) (node (node (lf 990878240020267148) (lf 828747553117241358) (lf 990878240020267148) (lf 990878240020267148)) (lf 61028331806791) (lf 1711431637323710524) (lf 12886081612))) (node (node (node (lf 11074084997) (lf 900815593455288348) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864341) (lf 1153022668803866632) (lf 64325255864341) (lf 64325255864341)) (lf 5973286937) (lf 3318163)) (node (node (lf 1171471) (lf 11678351436) (lf 1171471) (lf 1171471)) (node (lf 1564843) (lf 135253084520516) (lf 1564843) (lf 1564843)) (lf 1013431976714764496) (lf 107213927710748)) (node (node (lf 118207768879239) (lf 900825490804768822) (lf 118207768879239) (lf 118207768879239)) (node (lf 1035937878814244998) (lf 140753059381336) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7315693645) (lf 117660831105102)) (node (node (lf 1351843) (lf 13288824902) (lf 1351843) (lf 1351843)) (lf 6510223437) (lf 3514795) (lf 6715317487938654404632))) (node (node (node (lf 10134560903) (lf 105563585871900) (lf 10134560903) (lf 10134560903)) (node (lf 9002839869819446395028) (lf 15570419726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810643) (lf 3506545)) (node (node (lf 79724123619464) (lf 123158188621920) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228309023) (lf 135254426697816) (lf 4228309023) (lf 4228309023)) (lf 1892515) (lf 1008913529384468508)) (node (node (lf 48929945346069) (lf 117660629778510) (lf 48929945346069) (lf 48929945346069)) (lf 128106595147973) (lf 7986913395) (lf 85771571265564)) (node (node (lf 1035927981531652258) (lf 1098968479434702884) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14564352197) (lf 3490077) (lf 105564660236312))) (node (node (node (lf 110510650499205) (lf 94568603828254) (lf 110510650499205) (lf 110510650499205)) (node (lf 7010591510958326464662) (lf 130851950936086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761885) (lf 3539325)) (node (node (lf 29139004497941) (lf 105565331505206) (lf 29139004497941) (lf 29139004497941)) (node (lf 140750441922748) (lf 140753058955300) (lf 140750441922748) (lf 140750441922748)) (lf 16443547813) (lf 11543363651)) (node (node (lf 119309428007049) (lf 127553751810056) (lf 119309428007049) (lf 119309428007049)) (lf 8560226109437932765320) (lf 16577781943) (lf 109962840899656)) (node (node (lf 11611234443) (lf 1062957274601717828) (lf 11611234443) (lf 11611234443)) (lf 65426915254295) (lf 3195205) (lf 819738700165857304)))) (node (node (node (node (lf 7158066364012550996100) (lf 711654508266242076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 15570370568) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9076798002144061571222) (lf 3342675)) (node (node (lf 1207006483456303108) (lf 105563720089630) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 101717040857240) (lf 108863999754296) (lf 101717040857240) (lf 101717040857240)) (lf 12986944728738600517712) (lf 105563317362712)) (node (node (lf 30238650343447) (lf 8264961099116549947444) (lf 30238650343447) (lf 30238650343447)) (node (lf 15369543813) (lf 8707836089169320017990) (lf 15369543813) (lf 15369543813)) (lf 15638233288) (lf 963880277192015939)) (node (node (lf 1302559) (lf 1071941932995690510) (lf 1302559) (lf 1302559)) (lf 100949364644900102929465414) (lf 140753999085758) (lf 109960827093064))) (node (node (node (lf 13221601413) (lf 6715425576528734748700) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740181) (lf 8707754990291166740488) (lf 101716973740181) (lf 101716973740181)) (lf 123709622509721) (lf 3473761)) (node (node (lf 87420906365063) (lf 105565197271092) (lf 87420906365063) (lf 87420906365063)) (node (lf 1400987) (lf 15570878534) (lf 1400987) (lf 1400987)) (lf 1153045214430691536) (lf 819740898585133084)) (node (node (lf 118209782145171) (lf 8265042165009354391606) (lf 118209782145171) (lf 118209782145171)) (lf 44535120453701) (lf 130307833233580) (lf 711652313672171544)) (node (node (lf 1351717) (lf 15838576667) (lf 1351717) (lf 1351717)) (lf 15034097864) (lf 3227913) (lf 8264843990133075312664))) (node (node (node (lf 11208351879) (lf 900805692481929244) (lf 11208351879) (lf 11208351879)) (node (lf 93694038668630720082395158) (lf 101165002326036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827019) (lf 3408249)) (node (node (lf 114358941237384) (lf 117659287601228) (lf 114358941237384) (lf 114358941237384)) (node (lf 1581247) (lf 16510681206) (lf 1581247) (lf 1581247)) (lf 8929278100447367282850) (lf 86866519416862)) (node (node (lf 48932092846101) (lf 1008916274136842312) (lf 48932092846101) (lf 48932092846101)) (lf 128107668906183) (lf 1108019665060905138) (lf 105563720646686)) (node (node (lf 319525) (lf 891803996086911014) (lf 319525) (lf 319525)) (lf 14564237461) (lf 3440927) (lf 810743600639279128))) (node (node (node (lf 7379382255801213173892) (lf 105564794503198) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1515577) (lf 8707601875600417259542) (lf 1515577) (lf 1515577)) (lf 1826911) (lf 107212853870620)) (node (node (lf 10268876947) (lf 109964049104968) (lf 10268876947) (lf 10268876947)) (node (lf 565315) (lf 1044953873154506808) (lf 565315) (lf 565315)) (lf 6912794663) (lf 13087653964)) (node (node (lf 7969822186296669536392) (lf 698140415009931276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1663051) (lf 7986913337) (lf 819754097892048948)) (node (node (lf 8633859947400709554314) (lf 1071965573368102982) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 103367511432038939215151174) (lf 3162439) (lf 105563317452824))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912982040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 130857454231662) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 103367511432038389123694614) (lf 3424585)) (node (node (lf 1006739467) (lf 864790095105261598) (lf 1006739467) (lf 1006739467)) (node (lf 3825655833) (lf 15570599972) (lf 3825655833) (lf 3825655833)) (lf 6376054815) (lf 9664299075)) (node (node (lf 99516339658901) (lf 963880283097710664) (lf 99516339658901) (lf 99516339658901)) (node (lf 1630403) (lf 8707755023276515573828) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 100060658950198)) (node (node (lf 1286299) (lf 882790748511567884) (lf 1286299) (lf 1286299)) (lf 59928820162629) (lf 1693418338862694456) (lf 963869285968166964))) (node (node (node (lf 4630585349) (lf 105564660269084) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 1044925282630533128) (lf 12282405043) (lf 12282405043)) (lf 6510288983) (lf 3539287)) (node (node (lf 95117487743109) (lf 8265042151815214858270) (lf 95117487743109) (lf 95117487743109)) (node (lf 417819) (lf 135252279214136) (lf 417819) (lf 417819)) (lf 123710025179345) (lf 107212584894488)) (node (node (lf 87421443301523) (lf 1008911881727639604) (lf 87421443301523) (lf 87421443301523)) (node (lf 47834057990151) (lf 1044953874765119568) (lf 47834057990151) (lf 47834057990151)) (lf 16040943819) (lf 13086867532)) (node (node (lf 86441664369572064459407374) (lf 738675561106538518) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1712209) (lf 17248813248) (lf 117657408553038))) (node (node (node (lf 1543577607) (lf 7896017197248293535772) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025317) (lf 1153040260990173192) (lf 134702591025317) (lf 134702591025317)) (lf 123709622395033) (lf 3260771)) (node (node (lf 711647915559436422) (lf 900819992575541302) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 499741) (lf 15570960464) (lf 499741) (lf 499741)) (lf 1925349) (lf 85767007789084)) (node (node (lf 6715326495144419672198) (lf 109964048302152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 48933166964745) (lf 16040943791) (lf 83572548026392)) (node (node (lf 810742502000967812) (lf 747687708499165220) (lf 810742502000967812) (lf 810742502000967812)) (lf 7718232147) (lf 3244303) (lf 711652309108768792))) (node (node (node (lf 1122313) (lf 963856087936253980) (lf 1122313) (lf 1122313)) (node (lf 105015777091751) (lf 135249863294996) (lf 105015777091751) (lf 105015777091751)) (lf 999920077649821850) (lf 3219847)) (node (node (lf 12013707411) (lf 819754099905314868) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 135256305746036) (lf 1564847) (lf 1564847)) (lf 16443580645) (lf 1008893184392585246)) (node (node (lf 101715094462613) (lf 123151745400908) (lf 101715094462613) (lf 101715094462613)) (lf 128106595131529) (lf 16443547829) (lf 98967590404148)) (node (node (lf 3825524745) (lf 1107976778201088038) (lf 3825524745) (lf 3825524745)) (lf 1098999269854691476) (lf 3424567) (lf 1008901984243941400)))) (node (node (node (node (lf 1597573) (lf 774706007795548188) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 82472499068936) (lf 96218744414351) (lf 96218744414351)) (lf 119311441649815) (lf 3457357)) (node (node (lf 11476787339) (lf 7896017198347805163550) (lf 11476787339) (lf 11476787339)) (node (lf 466969) (lf 114360350015526) (lf 466969) (lf 466969)) (lf 15101321375) (lf 123158389719136)) (node (node (lf 12147957909) (lf 123156980039756) (lf 12147957909) (lf 12147957909)) (node (lf 11953832472922519257092) (lf 1044953873959813188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16577781927) (lf 13087801420)) (node (node (lf 10478164998020038606868) (lf 1062934733606715404) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 100344827939109294114947140) (lf 208914994790460) (lf 963870385479794742))) (node (node (node (lf 4630814725) (lf 810743600907714588) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 9002758780282980319240) (lf 16308953267) (lf 16308953267)) (lf 5973401625) (lf 3473755)) (node (node (lf 774704907479523466) (lf 963857187447881758) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1548459) (lf 118760409858116) (lf 1548459) (lf 1548459)) (lf 141302345474265) (lf 711654507528044572)) (node (node (lf 100615985504407) (lf 98961281613876) (lf 100615985504407) (lf 100615985504407)) (node (lf 118210990497927) (lf 1062977069904658520) (lf 118210990497927) (lf 118210990497927)) (lf 7315742797) (lf 123151745384515)) (node (node (lf 999903581552459918) (lf 11141341222) (lf 999903581552459918) (lf 999903581552459918)) (lf 5436465225) (lf 3350935) (lf 774704908015468568))) (node (node (node (lf 4764917767) (lf 7896026204447548293148) (lf 4764917767) (lf 4764917767)) (node (lf 6936804533563976614036) (lf 15570403340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778315) (lf 3408241)) (node (node (lf 114908697059469) (lf 12886310988) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685058221) (lf 17181573200) (lf 12685058221) (lf 12685058221)) (lf 1925351) (lf 963856087936163868)) (node (node (lf 7896026205551489900678) (lf 12885540940) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 48933703852041) (lf 909393) (lf 94568470151196)) (node (node (lf 1368103) (lf 127554355945508) (lf 1368103) (lf 1368103)) (lf 1990867) (lf 3424537) (lf 95669055586328))) (node (node (node (lf 110510650499207) (lf 105564660285470) (lf 110510650499207) (lf 110510650499207)) (node (lf 135802102669463) (lf 118757322850326) (lf 135802102669463) (lf 135802102669463)) (lf 6510321693) (lf 3441021)) (node (node (lf 7748434236364146507923) (lf 98967724081204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624304824) (lf 1044936279626022948) (lf 106115624304824) (lf 106115624304824)) (lf 15906676933) (lf 12886310979)) (node (node (lf 101715094446217) (lf 747682759421771784) (lf 101715094446217) (lf 101715094446217)) (lf 128107668906121) (lf 13798700558169410289718) (lf 123156846215264)) (node (node (lf 466953) (lf 891820488761327684) (lf 466953) (lf 466953)) (lf 1761367) (lf 3350935) (lf 7896017195049270280216)))) (node (node (node (node (lf 1204363) (lf 864778000342958108) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 101164197019656) (lf 131403384938639) (lf 131403384938639)) (lf 135804116066455) (lf 3440975)) (node (node (lf 42333143932939) (lf 819741998834958366) (lf 42333143932939) (lf 42333143932939)) (node (lf 106115288703129) (lf 130853024677926) (lf 106115288703129) (lf 106115288703129)) (lf 1843297) (lf 94568201084952)) (node (node (lf 12147925125) (lf 864791196093300788) (lf 12147925125) (lf 12147925125)) (node (lf 15369576645) (lf 1044949476047454278) (lf 15369576645) (lf 15369576645)) (lf 128108541542600) (lf 109964249628744)) (node (node (lf 990895282651873428) (lf 882790748645785614) (lf 990895282651873428) (lf 990895282651873428)) (lf 44535523106831) (lf 17249001711) (lf 12886081614))) (node (node (node (lf 13221568645) (lf 95667981221916) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337380) (lf 1044942874816839688) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101272279) (lf 3375457)) (node (node (lf 1216014781350232070) (lf 11678351438) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1564827) (lf 17181474884) (lf 1564827) (lf 1564827)) (lf 1153045214564942040) (lf 95667981148188)) (node (node (lf 118209782161559) (lf 105565330702390) (lf 118209782161559) (lf 118209782161559)) (node (lf 8486466154191170060422) (lf 140753327947884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906717924) (lf 123151745400899)) (node (node (lf 1368227) (lf 13959913552) (lf 1368227) (lf 1368227)) (lf 6510223433) (lf 3547567) (lf 864776900562878488))) (node (node (node (lf 11208302727) (lf 105563585888284) (lf 11208302727) (lf 11208302727)) (node (lf 9002857884217955877012) (lf 129751902421006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810635) (lf 3252619)) (node (node (lf 936828446616682632) (lf 109962706124872) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575607) (lf 17181638744) (lf 12953575607) (lf 12953575607)) (lf 1990891) (lf 94568603738142)) (node (node (lf 48929945346057) (lf 123158187999310) (lf 48929945346057) (lf 48929945346057)) (lf 110514274869385) (lf 7852679251) (lf 963856091828633628)) (node (node (lf 1035923583015338118) (lf 1107975678689460260) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14564352149) (lf 3522845) (lf 94568201158680))) (node (node (node (lf 110511187370117) (lf 963864888861179934) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361651925158) (lf 135249997512726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843421) (lf 3383707)) (node (node (lf 10182836929063844724740) (lf 900819992709759030) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140750441922744) (lf 1044936279760240678) (lf 140750441922744) (lf 140750441922744)) (lf 15369543845) (lf 123156845822019)) (node (node (lf 828746454143238280) (lf 1062934733338279944) (lf 828746454143238280) (lf 828746454143238280)) (lf 8560262138234951729288) (lf 16577650871) (lf 11678122062)) (node (node (lf 15772000427) (lf 1071964473856475204) (lf 15772000427) (lf 15772000427)) (lf 65426781003847) (lf 3227973) (lf 8264961083723387158552)))) (node (node (node (node (lf 1089541) (lf 7895918118056491204636) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 129751499767816) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9076770979996205891734) (lf 3359063)) (node (node (lf 86321394720907) (lf 105563720106014) (lf 86321394720907) (lf 86321394720907)) (node (lf 105565532897432) (lf 114361557975096) (lf 105565532897432) (lf 105565532897432)) (lf 1585320401457348696) (lf 900803493190197272)) (node (node (lf 47830836387863) (lf 900825490670551092) (lf 47830836387863) (lf 47830836387863)) (node (lf 1026930679425286276) (lf 9076770970644182138950) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1925227) (lf 963880284506996808)) (node (node (lf 10551816850382935736334) (lf 747682760227078164) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 100948774286038799349235726) (lf 140753998954686) (lf 1008916277358231624))) (node (node (node (lf 11074183301) (lf 864790094971043868) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 1153030365385375752) (lf 99517816152213) (lf 99517816152213)) (lf 119311441666201) (lf 3490145)) (node (node (lf 96216999387271) (lf 98967589847092) (lf 96216999387271) (lf 96216999387271)) (node (lf 855787295240175770) (lf 129755660517446) (lf 855787295240175770) (lf 855787295240175770)) (lf 843877) (lf 878301993364799516)) (node (node (lf 100615985488007) (lf 100060793241654) (lf 100615985488007) (lf 100615985488007)) (lf 48933166964805) (lf 15906668716) (lf 94568201715736)) (node (node (lf 10773348927598900822020) (lf 15838961772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14027391120) (lf 3326217) (lf 774706007527112728))) (node (node (node (lf 13355835527) (lf 8265042150715703230492) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 114359142055956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1826971) (lf 3424633)) (node (node (lf 114358941221000) (lf 123156845822028) (lf 114358941221000) (lf 114358941221000)) (node (lf 12819292335) (lf 2097384) (lf 12819292335) (lf 12819292335)) (lf 7315693637) (lf 107212987531294)) (node (node (lf 48932092846089) (lf 963880277192065096) (lf 48932092846089) (lf 48932092846089)) (lf 128106595147913) (lf 2007157) (lf 86871082893342)) (node (node (lf 3825524773) (lf 936839992360697894) (lf 3825524773) (lf 3825524773)) (lf 14832672917) (lf 3522847) (lf 105564794454040))) (node (node (node (lf 900799099506311300) (lf 900815593589506078) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339772813337) (lf 8707610882799672016918) (lf 31339772813337) (lf 31339772813337)) (lf 6510338135) (lf 86871082819614)) (node (node (lf 99516339626131) (lf 12886327372) (lf 99516339626131) (lf 99516339626131)) (node (lf 581699) (lf 1099005864776204344) (lf 581699) (lf 581699)) (lf 16040927463) (lf 13087653966)) (node (node (lf 972878684850667656) (lf 10403020812) (lf 972878684850667656) (lf 972878684850667656)) (lf 5302231115) (lf 7986683961) (lf 105565197041716)) (node (node (lf 95119232770189) (lf 127557308735568) (lf 95119232770189) (lf 95119232770189)) (lf 103366625961301253300994070) (lf 3211591) (lf 963875883574804504))))) (node (node (node (node (node (lf 1106053) (lf 1008889885857775640) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 135255500742774) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311441748167) (lf 3457353)) (node (node (lf 5033271307) (lf 7379508364282998194206) (lf 5033271307) (lf 5033271307)) (node (lf 3825639449) (lf 129753378816036) (lf 3825639449) (lf 3825639449)) (lf 6375989279) (lf 9664315459)) (node (node (lf 10537345173) (lf 1008916279371497544) (lf 10537345173) (lf 10537345173)) (node (lf 1663171) (lf 1153030369411907652) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 1008906378532118582)) (node (node (lf 1302683) (lf 891797947766325260) (lf 1302683) (lf 1302683)) (lf 44535388872717) (lf 206716105588792) (lf 1008905282241953844))) (node (node (node (lf 2483134469) (lf 94568469594140) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 9002749773083725561864) (lf 12148170899) (lf 12148170899)) (lf 53332287348761) (lf 3359067)) (node (node (lf 95118293082253) (lf 86866653708318) (lf 95118293082253) (lf 95118293082253)) (node (lf 11584834534455200006170) (lf 17181376568) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 141302345490649) (lf 963853888912908312)) (node (node (lf 100615582834835) (lf 900818886621462580) (lf 100615582834835) (lf 100615582834835)) (node (lf 98530627489893313900199942) (lf 1062977069367787600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040943787) (lf 117653516156995)) (node (node (lf 855771350710796430) (lf 747682760361295894) (lf 855771350710796430) (lf 855771350710796430)) (lf 53331750412365) (lf 3195139) (lf 123154966773838))) (node (node (node (lf 4764803079) (lf 8264952078723155656732) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025301) (lf 1062977064535949320) (lf 134702591025301) (lf 134702591025301)) (lf 778333) (lf 3309923)) (node (node (lf 783705509597364358) (lf 100067101474870) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953559221) (lf 129756331606096) (lf 12953559221) (lf 12953559221)) (lf 1990885) (lf 107212853313564)) (node (node (lf 7895918115861830975622) (lf 109964048318536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 48933703852101) (lf 16040911023) (lf 963853892805378072)) (node (node (lf 1026919682631049378) (lf 828752501791981604) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5839151123) (lf 3277077) (lf 711652309242986520))) (node (node (node (lf 4899151881) (lf 1008892084881047580) (lf 4899151881) (lf 4899151881)) (node (lf 135802505339063) (lf 101165136543766) (lf 135802505339063) (lf 135802505339063)) (lf 1810525) (lf 3375485)) (node (node (lf 14161191059) (lf 105565197287476) (lf 14161191059) (lf 14161191059)) (node (lf 1564831) (lf 1044926384021225508) (lf 1564831) (lf 1564831)) (lf 15638241477) (lf 11678351523)) (node (node (lf 101715094462601) (lf 698134917183275016) (lf 101715094462601) (lf 101715094462601)) (lf 128107668971721) (lf 134706416615604) (lf 12886311056)) (node (node (lf 466981) (lf 882806692436803640) (lf 466981) (lf 466981)) (lf 1098997070428668052) (lf 3506487) (lf 864790094702608408)))) (node (node (node (node (lf 1138823) (lf 783713207050289180) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 6789077433839769534472) (lf 131403384971431) (lf 131403384971431)) (lf 135804250415255) (lf 3490125)) (node (node (lf 13624270987) (lf 8264952079822667284510) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719541) (lf 118758396592166) (lf 106115288719541) (lf 106115288719541)) (lf 1827031) (lf 702645109250031640)) (node (node (lf 99516339626117) (lf 117659421818958) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681079912863791333380) (lf 1153040265016705092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959) (lf 12885540931)) (node (node (lf 10478164998020038606860) (lf 1071941932861472780) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 100344237589254090412032012) (lf 208914994659388) (lf 1008906381753581622))) (node (node (node (lf 9463472261) (lf 819750800162471964) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 1153012773199069192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510288969) (lf 3490139)) (node (node (lf 774704907278172292) (lf 8265105202209998159902) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1548443) (lf 15570862148) (lf 1548443) (lf 1548443)) (lf 141302345474257) (lf 878288799225069596)) (node (node (lf 118208171548823) (lf 963869282075770932) (lf 118208171548823) (lf 118208171548823)) (node (lf 1035945575462789314) (lf 1099005866923688024) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315693645) (lf 123158389325900)) (node (node (lf 8191210140077751713934) (lf 12349300792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 6510223439) (lf 3449251) (lf 783712107270209560))) (node (node (node (lf 4765048839) (lf 8264961085922410414108) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 135249326424076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12765570287955020955674) (lf 3457393)) (node (node (lf 114908697059465) (lf 12886310990) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058205) (lf 15571026008) (lf 12685058205) (lf 12685058205)) (lf 1990887) (lf 963877533110681628)) (node (node (lf 1253401) (lf 117660629778508) (lf 1253401) (lf 1253401)) (lf 12101460473106039095364) (lf 893009) (lf 810733704497758236)) (node (node (lf 100617059360903) (lf 1062939682415673380) (lf 100617059360903) (lf 100617059360903)) (lf 1728659) (lf 3375389) (lf 810742501127651352))) (node (node (node (lf 110511187370119) (lf 900814494077878302) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617327796375) (lf 15570485270) (lf 100617327796375) (lf 100617327796375)) (lf 761933) (lf 3473789)) (node (node (lf 1220629) (lf 963869287981432884) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 1153022670682914852) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906676901) (lf 11544059980)) (node (node (lf 119307280490633) (lf 882790748243132424) (lf 119307280490633) (lf 119307280490633)) (lf 8560262142083443769540) (lf 16577880247) (lf 98967724621876)) (node (node (lf 1400875) (lf 936856485035114564) (lf 1400875) (lf 1400875)) (lf 65426915254343) (lf 3547567) (lf 8264952076524132401176)))) (node (node (node (node (lf 1597579) (lf 7379409283991684235292) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 114358336749576) (lf 855780147877691534) (lf 855780147877691534)) (lf 9076798002144061571270) (lf 3457359)) (node (node (lf 42333143932933) (lf 8264961087021922041886) (lf 42333143932933) (lf 42333143932933)) (node (lf 105565532897460) (lf 135251071254566) (lf 105565532897460) (lf 105565532897460)) (lf 53332555800657) (lf 810731500307120152)) (node (node (lf 6641530511650192507012) (lf 819754093328646196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 13490495621) (lf 8707800060372300988486) (lf 13490495621) (lf 13490495621)) (lf 128108541542600) (lf 109956397858883)) (node (node (lf 990895282651873420) (lf 936833944174329870) (lf 990895282651873420) (lf 990895282651873420)) (lf 61028331806735) (lf 17248936159) (lf 117660630253654))) (node (node (node (lf 10000375941) (lf 963865988238589980) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 1153029265873731592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14564384969) (lf 3408225)) (node (node (lf 87420906365067) (lf 117659422523478) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466539) (lf 114362497499206) (lf 1466539) (lf 1466539)) (lf 1153045214564942032) (lf 107214061928476)) (node (node (lf 100615985488019) (lf 963875885588070454) (lf 100615985488019) (lf 100615985488019)) (node (lf 1035945575395639430) (lf 1108019664321953908) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307833233580) (lf 123158389325902)) (node (node (lf 1400995) (lf 14496784472) (lf 1400995) (lf 1400995)) (lf 12396644407632502292552) (lf 3178761) (lf 702645109854011416))) (node (node (node (lf 13355786375) (lf 963875883843239964) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424645268) (lf 135249460641806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810587) (lf 3277175)) (node (node (lf 936828446616682632) (lf 1008916279237279816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575599) (lf 15839592556) (lf 12953575599) (lf 12953575599)) (lf 1925315) (lf 810734798842003486)) (node (node (lf 31337759285257) (lf 1008923977160851542) (lf 31337759285257) (lf 31337759285257)) (lf 128107132035271) (lf 16577896691) (lf 1008892088102420508)) (node (node (lf 1035927981061849222) (lf 828753601303609382) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14161584277) (lf 3359007) (lf 963864888458526744))) (node (node (node (lf 110511187435657) (lf 1008900885134966814) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361651925142) (lf 17181098006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101304989) (lf 107212852977692)) (node (node (lf 86321931657363) (lf 100067235692598) (lf 86321931657363) (lf 86321931657363)) (node (lf 140750441906360) (lf 1044949473899970598) (lf 140750441906360) (lf 140750441906360)) (lf 7449927751) (lf 12886327331)) (node (node (lf 972861642219094152) (lf 1071941932593037320) (lf 972861642219094152) (lf 972861642219094152)) (lf 8560262142083443769480) (lf 1112522164304265398) (lf 117659422294102)) (node (node (lf 11745452171) (lf 936857584546742342) (lf 11745452171) (lf 11745452171)) (lf 47834326425623) (lf 3260741) (lf 900825488791502872)))) (node (node (node (node (lf 872488965) (lf 8264852999531353325596) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 130851011411976) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9076798002144061472918) (lf 3408215)) (node (node (lf 95117487743115) (lf 963875883977457694) (lf 95117487743115) (lf 95117487743115)) (node (lf 105565532881048) (lf 118759604551736) (lf 105565532881048) (lf 105565532881048)) (lf 1585320401457348688) (lf 83567984533528)) (node (node (lf 47832447000599) (lf 105565196484660) (lf 47832447000599) (lf 47832447000599)) (node (lf 1630279) (lf 1153040265150922822) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 1008916274136809539)) (node (node (lf 10551960965571011592206) (lf 936833944576983060) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100949364581849158054887438) (lf 140753462083774) (lf 9664315468))) (node (node (node (lf 13221666949) (lf 7379508363183486566428) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 1044949471886704648) (lf 103916265447589) (lf 103916265447589)) (lf 15101272265) (lf 3514795)) (node (node (lf 96217938927759) (lf 963869287847215156) (lf 96217938927759) (lf 96217938927759)) (node (lf 1548349) (lf 135253218738246) (lf 1548349) (lf 1548349)) (lf 843811) (lf 105563585798172)) (node (node (lf 118208171532423) (lf 963870381587398710) (lf 118208171532423) (lf 118208171532423)) (lf 40136939708425) (lf 1957999) (lf 810731505474502680)) (node (node (lf 99517413499013) (lf 15973179502) (lf 99517413499013) (lf 99517413499013)) (lf 15034097808) (lf 3195149) (lf 6641539518842936737816))) (node (node (node (lf 11208417415) (lf 85767142080540) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 118757188632596) (lf 101717107957927) (lf 101717107957927)) (lf 1728715) (lf 3449251)) (node (node (lf 1543675923) (lf 117659287601230) (lf 1543675923) (lf 1543675923)) (node (lf 12819292319) (lf 135255768875116) (lf 12819292319) (lf 12819292319)) (lf 7852564549) (lf 86866653634590)) (node (node (lf 10330573028832560988180) (lf 1008916274136858696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 128107132035269) (lf 958579) (lf 963857191340261406)) (node (node (lf 2617548809) (lf 972868789379727398) (lf 2617548809) (lf 2617548809)) (lf 16443285653) (lf 3326245) (lf 95667712786456))) (node (node (node (lf 900803497552822404) (lf 95668115439646) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825655861) (lf 91270471270436) (lf 3825655861) (lf 3825655861)) (lf 6510338127) (lf 11543904323)) (node (node (lf 10537312403) (lf 12886327374) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 1108013064030961720) (lf 614467) (lf 614467)) (lf 16577798375) (lf 123156980039747)) (node (node (lf 972878684850651272) (lf 738675560435449868) (lf 972878684850651272) (lf 972878684850651272)) (lf 15772246155) (lf 7852466233) (lf 900818891184865332)) (node (node (lf 130303739125925) (lf 1062963871671484496) (lf 130303739125925) (lf 130303739125925)) (lf 103367511432038939215151126) (lf 3227975) (lf 1008911879848591384))))) (node (node (node (node (node (lf 1138821) (lf 963853888912998424) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674252) (lf 17181769883) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 122610110881991) (lf 3375437)) (node (node (lf 9597722763) (lf 810734799445983262) (lf 9597722763) (lf 9597722763)) (node (lf 466997) (lf 130852890460196) (lf 466997) (lf 466997)) (lf 15101321431) (lf 13087408206)) (node (node (lf 99516071190661) (lf 11677581388) (lf 99516071190661) (lf 99516071190661)) (node (lf 1728707) (lf 1044949475913236548) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 109964048269379)) (node (node (lf 1269907) (lf 936833944040112140) (lf 1269907) (lf 1269907)) (lf 59928820162573) (lf 206715971371064) (lf 105565331259446))) (node (node (node (lf 4630618117) (lf 963864888726962204) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 1153011673687425032) (lf 16308936883) (lf 16308936883)) (lf 5973401673) (lf 3391835)) (node (node (lf 95118293049477) (lf 963857187447865374) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564861) (lf 108864805060676) (lf 1564861) (lf 1564861)) (lf 141302345490641) (lf 963877532842246168)) (node (node (lf 118207768879251) (lf 900818886755680308) (lf 118207768879251) (lf 118207768879251)) (node (lf 98531217785703672605851654) (lf 1153051260938453072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941613) (lf 117660831105100)) (node (node (lf 999886538786652302) (lf 127553751924758) (lf 999886538786652302) (lf 999886538786652302)) (lf 5436465229) (lf 3219847) (lf 1008923973939626070))) (node (node (node (lf 1543626759) (lf 819740899189112860) (lf 1543626759) (lf 1543626759)) (node (lf 134702859460757) (lf 1071984263790706696) (lf 134702859460757) (lf 134702859460757)) (lf 761939) (lf 3285391)) (node (node (lf 783713206178758790) (lf 1008906383632629814) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953559213) (lf 130855843250256) (lf 12953559213) (lf 12953559213)) (lf 1876163) (lf 85767142006812)) (node (node (lf 7896026205551489900690) (lf 963880284305670216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 44535120437257) (lf 131407344877742) (lf 1008889889079164952)) (node (node (lf 1026915284114751620) (lf 891802896575283236) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12470512451469747699730) (lf 3326229) (lf 7895918115857467949080))) (node (node (node (lf 9740205143286557491204) (lf 95669055635486) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107859607) (lf 108861718052886) (lf 101717107859607) (lf 101717107859607)) (lf 6510321741) (lf 3391869)) (node (node (lf 12013723795) (lf 900818893198131252) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744825) (lf 9002758795676143108132) (lf 141300197744825) (lf 141300197744825)) (lf 15638241445) (lf 13087654060)) (node (node (lf 119307280507017) (lf 10402988040) (lf 119307280507017) (lf 119307280507017)) (lf 119311039013001) (lf 2023543) (lf 11543904332)) (node (node (lf 303113) (lf 127555698122808) (lf 303113) (lf 303113)) (lf 1098999269451923604) (lf 3522871) (lf 7379508360984463310872)))) (node (node (node (node (lf 1204359) (lf 6641539521041959993372) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 90169080578056) (lf 131403384971407) (lf 131403384971407)) (lf 135804116164807) (lf 3359055)) (node (node (lf 7453250302387237781643) (lf 864791194616905758) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107974297) (lf 15570616358) (lf 101717107974297) (lf 101717107974297)) (lf 14967038111) (lf 878287699444989976)) (node (node (lf 10537312389) (lf 123156980039758) (lf 10537312389) (lf 10537312389)) (node (lf 11953940559313576148996) (lf 1062977068562481220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 128108541542600) (lf 117660629778499)) (node (node (lf 846763051944411276) (lf 747682759824424974) (lf 846763051944411276) (lf 846763051944411276)) (lf 100344827939109294114947084) (lf 208914457788476) (lf 109964048859208))) (node (node (node (lf 10000343173) (lf 105564794486812) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 1044936277746974728) (lf 1482805) (lf 1482805)) (lf 6510288921) (lf 3539291)) (node (node (lf 774704907479523460) (lf 98967724851252) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1564851) (lf 129755526299716) (lf 1564851) (lf 1564851)) (lf 141302345441489) (lf 94568469520412)) (node (node (lf 100615582834823) (lf 963869282075787316) (lf 100615582834823) (lf 100615582834823)) (node (lf 963880284776317062) (lf 1108013066178445400) (lf 963880284776317062) (lf 963880284776317062)) (lf 893005) (lf 117653516173379)) (node (node (lf 303139) (lf 13154607172) (lf 303139) (lf 303139)) (lf 5436448841) (lf 3482023) (lf 6641530511643681980440))) (node (node (node (lf 9597689991) (lf 900825489059938332) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759956) (lf 114358739402766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827037) (lf 3482023)) (node (node (lf 114908697043081) (lf 117660630483030) (lf 114908697043081) (lf 114908697043081)) (node (lf 12684992669) (lf 130856380121176) (lf 12684992669) (lf 12684992669)) (lf 1892547) (lf 1008892084880957468)) (node (node (lf 13745439023113) (lf 123158187999308) (lf 13745439023113) (lf 13745439023113)) (lf 12101460473106039095304) (lf 202317522370640) (lf 105563586428956)) (node (node (lf 819750800901554310) (lf 1071946881670430756) (lf 819750800901554310) (lf 819750800901554310)) (lf 14430134419) (lf 3391773) (lf 819749700382408728))) (node (node (node (lf 84122371432581) (lf 94568603811870) (lf 84122371432581) (lf 84122371432581)) (node (lf 135801968320663) (lf 129752439291926) (lf 135801968320663) (lf 135801968320663)) (lf 6241755165) (lf 3506557)) (node (node (lf 15944596496403) (lf 1008905284255219764) (lf 15944596496403) (lf 15944596496403)) (node (lf 1153027620231151800) (lf 8707836070477622345764) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443547845) (lf 13087637580)) (node (node (lf 119309428007061) (lf 936833943771676680) (lf 119309428007061) (lf 119309428007061)) (lf 7969930299079227113608) (lf 16577781975) (lf 12886327440)) (node (node (lf 11745468587) (lf 127556503429188) (lf 11745468587) (lf 11745468587)) (lf 48934106488855) (lf 3178821) (lf 864791194214252568)))) (node (node (node (node (lf 1597587) (lf 711654508132024348) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 118756383326216) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8191327264458147414166) (lf 3244369)) (node (node (lf 1207006482449645572) (lf 900825489194156062) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 864792845495992472) (lf 107764488110136) (lf 864792845495992472) (lf 864792845495992472)) (lf 12986944728738600517712) (lf 819738699561877528)) (node (node (lf 1237015) (lf 7896026217641687826484) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 1044953874094030918) (lf 125907571875973) (lf 125907571875973)) (lf 15638249672) (lf 109964249645128)) (node (node (lf 8117414155484147122316) (lf 127553751859214) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 61028197523471) (lf 140753999085790) (lf 123158188392544))) (node (node (node (lf 11074117765) (lf 1008901984512376860) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740197) (lf 1044943974328483848) (lf 101716973740197) (lf 101716973740197)) (lf 14564384921) (lf 3440993)) (node (node (lf 96216999387275) (lf 123156980662368) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466523) (lf 118760544075846) (lf 1466523) (lf 1466523)) (lf 1153045214564909264) (lf 810733699330375708)) (node (node (lf 118208171532435) (lf 1008911881861857334) (lf 118208171532435) (lf 118208171532435)) (lf 1646665) (lf 15906717868) (lf 1008923970718318659)) (node (node (lf 1466531) (lf 1900699) (lf 1466531) (lf 1466531)) (lf 123709085524113) (lf 3211529) (lf 7895909108658213191704))) (node (node (node (lf 10134610055) (lf 1008911880117026844) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 82473304375316) (lf 1499191) (lf 1499191)) (lf 1827027) (lf 3375481)) (node (node (lf 114358941237388) (lf 11543363660) (lf 114358941237388) (lf 114358941237388)) (node (lf 12953575583) (lf 16376463476) (lf 12953575583) (lf 12953575583)) (lf 1990851) (lf 105563720015902)) (node (node (lf 48929945329673) (lf 109956397891656) (lf 48929945329673) (lf 48929945329673)) (lf 114912455614601) (lf 16309182643) (lf 810734804009386014)) (node (node (lf 8486322024707295297670) (lf 882796796832153638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14832836757) (lf 3408159) (lf 1008900884732313624))) (node (node (node (lf 684626317392527492) (lf 810743601041932318) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 9076653868811560468630) (lf 6789140491931134230550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810589) (lf 85771571191836)) (node (node (lf 99516071190675) (lf 1008906383766847542) (lf 99516071190675) (lf 99516071190675)) (node (lf 1597507) (lf 140753058971686) (lf 1597507) (lf 1597507)) (lf 7986798663) (lf 109962841055304)) (node (node (lf 972878684850667668) (lf 698139315498287116) (lf 972878684850667668) (lf 972878684850667668)) (lf 8560262142083443753096) (lf 7986913369) (lf 123156980432992)) (node (node (lf 15772016811) (lf 127556637646918) (lf 15772016811) (lf 15772016811)) (lf 65426780905495) (lf 3342661) (lf 105563317436440)))) (node (node (node (node (lf 1409359877) (lf 810742501396086812) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 135249057988616) (lf 1466419) (lf 1466419)) (lf 9076798001593970114710) (lf 3424599)) (node (node (lf 95118293049483) (lf 1008911880251244574) (lf 95118293049483) (lf 95118293049483)) (node (lf 516157) (lf 15570763832) (lf 516157) (lf 516157)) (lf 1585320401457315920) (lf 107212584878104)) (node (node (lf 47832447049751) (lf 105565196501044) (lf 47832447049751) (lf 47832447049751)) (node (lf 47834058006599) (lf 1062977068696698950) (lf 47834058006599) (lf 47834058006599)) (lf 15906726091) (lf 1008916280780783688)) (node (node (lf 10551960982613777399830) (lf 127553751908372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100949364644900102929465358) (lf 135255903944894) (lf 117657408553036))) (node (node (node (lf 13221798021) (lf 810733699934355484) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447573) (lf 8707800026287440527368) (lf 103916265447573) (lf 103916265447573)) (lf 15101272217) (lf 3539297)) (node (node (lf 96217938911371) (lf 1008905284121002036) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094074909) (lf 17181491270) (lf 4094074909) (lf 4094074909)) (lf 106994141370981130044981282) (lf 107215269888028)) (node (node (lf 118209782210711) (lf 1008906378532192310) (lf 118209782210711) (lf 118209782210711)) (lf 48933703852103) (lf 7449960527) (lf 105563317993496)) (node (node (lf 125906229502117) (lf 16510050422) (lf 125906229502117) (lf 125906229502117)) (lf 123159329702032) (lf 3244301) (lf 864778000074522648))) (node (node (node (lf 13355901063) (lf 963856087936237596) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957911) (lf 15570468884) (lf 101717107957911) (lf 101717107957911)) (lf 1728667) (lf 3506553)) (node (node (lf 5570207763) (lf 123156845822030) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 17181802604) (lf 1564855) (lf 1564855)) (lf 6778560549) (lf 107212987547678)) (node (node (lf 10330573028832560988168) (lf 8265105225299742343240) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114912455598217) (lf 958517) (lf 1008893187614048286)) (node (node (lf 466983) (lf 127554490163238) (lf 466983) (lf 466983)) (lf 1098999269854691524) (lf 3424565) (lf 95667712802840))) (node (node (node (lf 900803498022609030) (lf 95668115456030) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825655833) (lf 114360215797796) (lf 3825655833) (lf 3825655833)) (lf 6510338079) (lf 13087637648)) (node (node (lf 12147925139) (lf 117660630499414) (lf 12147925139) (lf 12147925139)) (node (lf 680003) (lf 7969885260326791331908) (lf 680003) (lf 680003)) (lf 15638257863) (lf 98961147322420)) (node (node (lf 237595) (lf 747682759690207244) (lf 237595) (lf 237595)) (lf 128656485138570) (lf 206716105818200) (lf 98965710798900)) (node (node (lf 130303739076749) (lf 1071971070926241872) (lf 130303739076749) (lf 130303739076749)) (lf 103367511405016791359471638) (lf 3342663) (lf 8265042148516679974936))))))
set_option maxRecDepth 524288 in
private def p19333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189422646198c5a11322d4c62708990f1e30c83c6800716a40014c278306309a619c50506592fde0248c3297eb10cc5fa44f982e22fda12ac30304a9013602684f8835b06140d64bb5860a2ed2625c2d516c52ece02e8bb281d7061c07541f9836a07e20e9c1b303a507460d981d086ff0c141bf418f8306063a0c8c1830321065e0c18196839306c40e441c5836207120e3c1b1038d073e0d981ce86670c0c199422d836e08b20e1c1b10385069e0c281a6834b06140d24b4985862d2218dc30106352e7602e8b9c882714242094c0b80ba302a5dcc2df17712e160308b84974f0c045d34c498032133c0e94c4787921052622c1230031082605a8018840b08141558208988701545c44c4180aa2f462828ba296a313ac206421185b62d420eac05303662f44283820d0422075460cc25d05752e760d9826f17392fb60d982690a160742314c1b318311026284840887b70f6c5f6461f889a187c32e8628987f02242314c198a16306261ec51d0a6530ee0b58c3a87a70f4c23144138606017c209833286630c0c02a8330847f05a411f416d82da30ee017807c9873122425a45e9866e145a152c6730bd20a9261bc4cb0a21198627e8660986b0dac28b4c1d89c23072619c4f5072e0c9a618c4d30a8d30be0b6802f00f130b618184ff06b60cc25bfc1b316fd0fa60b0807c87cb0f9422883e89857138c5e44c298166170c2fe4c2788ee0642610c511175f130c2a34661984215d22f7c4fd175d1726280830f86c6056a090c02901ba0c3c09085ef0cc21722206c30100720c6a11fc40d04d6051a11cc23f04720aea612c4cf09a20062611c25f05750d4627f835102b530862628510983f13842884c1d8a3a14d260dc2e30575306613481d4982f14742a34c1589fa1442609c4e118192f3e2e785d68be32f3c2f84c1180461072607c4e3181b14042884c0b8a022eca604c1b303a9301e17284910b35301617284910351300e2ba85030b4d107617c84dd061d106e20d8457083918fe030863e980310dc5ffc3c908312ff616c8b608b87194c2e14bfb801200140a14bf9800a0512196c30306592fde1b5807e84ab016c198425184aa0aa41284bf588e6121c2584b7f80c22dfa5f9c12d091e10625f8c10508ee0f8a204c409065929661ae815b89ca143a0a5c14b14b2055c54e414b82aa056c52e41478296003c0a34bef85161f9229dc473087a12c229bc53b098614da5f6c3d508c515562aa856497d71554277856484cb11cc5f4426184ca098415d4be9891212c25f3c2db04e12f96070814481d30614074846297bf03f45ef4be38b4212da5f0c2d5171512e616382d905e112de25c844f096d178e32e85e297bf11dc24f4bdd840608240f880a8832b060c0ca4bdb891612c25ecc08701852f5e0da81f100312f5616a82ea89f313e4193c2fb064d2be611182ba8af315e42bb8af897a706cc28384d897a3141c02981d2979f198c2db4bcd87a2118a2fcc5f90cc216d25e5c1ef04292f2627d85108cb719ac2c185ad8b5a196a186c2f906192f1e33085f8978b2a3c0ec8a829787014403c458b8582162a5e0c4fb0a1d2efe2a381ef05752ef617281a897770dec233838c835b04b424781ac815f1244172859c815702ac00380ae968b0b745a24bb9891a15cc2cd4bb783020b4408c819e835306140d445a78912168416c859c85eb0ff45bd85d885e706c401884f104860722040c2f5054e0bca03fc081000a01fa2d2c0030b4e16925dac52306fd0cd602f83348b9719742e543358606104c2848334976706cc13381d4976306cc28081d2975f138c2884bad84560aea139c22304e52eae18081b1007e00625d4c3c908c526664cc8462974f13cc01f831a974b13fc5d145dd81c60aea2d5c5ab0bb9171e2d585c6811f0624047432f86060cba5d1c30306612e7e28682168c7f0c0c5cf45b38bb612742d9863e972311fc24288de8bab2e442ea4ba18bea19920ebc1d70a0e142c2cf4b9f8a1a0cc25cec50b03a92e6e0d981d6973303840a14b97859e064a5cac3c107c12e4e23e846b07361274307c60f172319cc3194b8f821e03f400c4b8d81f2042400c4b8b83de086a0c9c47703252e261818334970f2df424e4b85836614340eb4b8385920bc22dfc6530b7d2de60c18b788beb19cc30745c581e617d432385c49703198c2f84b7f8a1a075230dc6730c3518562e786348b5f16bc30a4b7d8cce18d25bdc5ad0c3d2de6164819496ef0b1c5ae45d1897e17442f74b75830a06240614b738abe0b042c64b718bbe19743354b6f83de085a5b6c4fd0a1d2dae2718565099a143a28cca9f0afa2b3228bc517098214625b4c5b10cdd2d9e048852716b919362d7864c96cb199c5ac4b63858e0baa5acc2bf16b12d861498b3896bf06d40db82ba96bb07bc1034b5b8aee2b325acc4710abe16322e7c6690b9d03a607481a896af0c14183846296ab0b2c0de820096a7044424f4b5184462d3e0f782cb05752d360bf847103152d2e110825a969311c42c64b47821605f25a2c185025606a25a1c4fb1683138c2874b3f81c200620d5c18503552cf61e483e28ccf19a43334b3b8ce6175259cc2c505d5190616582028ba3198432045b18b62174259bc3ad08fa12720c9c183020a064a250c4d3099606140d4812d025615d224fc183032511162508445093d) (ReplayFast.packedGroup 6 0x262c4e689f1070a19fc4fe80cd03ce25ca500c1b318912786180854913e5270e0c48185018d261e0c381891ad9144e4f082ad0572081c50081870312144c4e186ed130e35ac4b48d6d838e06c426380188ddb061c0c486ed0dde00624c3c987070e0e0c4c14987930e0e244f649c385720acc10a86e68a270ab415c82071402061c0c48bab0a2625ae4d4836312d325a40ec81e712d525a64e181e112d126a64e581d913bd144e15682b9040e06240c38301003228044d484d10992076428989de935306240c38bab135135ae0668b7493c30ab415c82071402061c0c489e11ad600640d88d6c9ad70ab415c8207140227846b58d6d83b227326b5c4c7038d28060c38189036600642638d6b131628040e389cc94030c044f884c70a0e1bbc1c289fd1402079c289836912e535ae3778d6b1312131c5e44d6b898e0c041c48bc913dd1b9e0c381890dce35a637280189acf046c0ce41c5848607126b2c477011a118a6b1c46b19b5358609b813d0031357e1e4841e9abb0f2421a83e09ab707d410d4d5988ce347a6abc2dd091e04fc0d4412b85ba04ac0d24d55891e04b40d34d53873635462d786209a9f123c09681a89a9b0b7409d81a49a97117422c84189a9306846a3c5d50935350621b8d40960f2c1c51e833d1625087628f837e8433087415882189a8b04146134d2f859a34ba6a1c0b10345350608283e09a7f0b8c2ce4d3d890e10e425842ef85b216841774d3b8a16074269cc091031d34de2348b729a6b087c15d4799875a1e62177c2c505260bba699c059039d330e21f8cc29a6312242594d2f8206063a677c0ed19dd34b616a8b609a5711b42c74d29839a0a62693c65b169130e62d08c389a4b01740e74b7196e208ca660c4731981348e110827d046534862af858a9a3f0dec1c74be7839a2f9a68ec003097d346e297858e98d30b4c634465f8c1a197a68cc2cf014a063c07a810100d22f5c67c4d178762125a689c0a31a2534560f782e30435344e04e80189a23024465c4d0f8a5e0dec2c785eb8bd60e2a686c37b0715342e297838a9a13088411ac2c10469178e2f185d89a0f13bc18d4d058a0e0742661c4891985340e02c821a99f70b3c67d4d01879a03aa67fc1cd19fb02ec10a4cfb88ea32da67cc0a5031e081c100810119e933de1008cf589da072211ac2350bbe19ac2c64cf3858e332a678c3c9082d33be2ad824e873f0dec1cf4ced80b20062675c3bb096d33a602780c699cf19bc672c60d092d338e2458b44998f0b846634ce18846111266fc509065933761638cd299b703c40c54cd98cce2dca66bc25319ab0ad41014cd385b216841784cd1861203b41f04ccf8b4e11cc66082d90912166c618cc030a0630c2666c2d905dd332e16a82f09637109c58d4cc9863e1002660c4871981331e05e863c998b10fc661c4730965330621984b2997f14040e84cbd8a120cc22f5c5eb0cdd32ee3368cb98c160e3a65bc0a5032932d61008cb383e614ca658c03d0c89039601d80e4995f13a42b28cad89a614ca59cc2d3051a2ce2655c4e7038932a623a8b78994f11d40ca4ca580be0cba5f2c16117c9328e2738ca18062071a317c35b0c5d2cfe02b8b3e81c7038c11640e581ca045264fc4890b352f4602d8bd087af01641eb4c9d899a30c2646c03b1919326e24781aa993300140e44c9789ce2f2264ac61d07f1324e0448bb48a4b14940fc4c918076092463e440784860722202c407080a118a647c4e506ba1032639c03f18e5189e1c7860b0c4d32362738c8b84820722642c4ff1909193e26f864e9913139c2884275844609d2643c3650a2d32161aa8254990713fc1ac8514990314340e945f9808217e25fbc4e7181917e65fb85f900cd2f0e0b38bc298ff00c403d4c7d89e2072263dc44f083131e609380ea98ef00c40298c7298eb115c2584c738a02139c638cc0903a6072410881c689e713cc0e4415b8a02056a637c03306be01ea0e1c031038531b602a835b00f531ae02a8c2c8c7700a4185420981c208245f243d7842618ea1e9c3d707a531a614882ea85db0b4c1764c67893616a431a4c29809230a45fb4c658446092a543c4cb0a652a1653f8a830a9a152c5438a8518c713845e44c6185be0aea62fc25f0291091612283de98bb18942e64c5b8a0a2e2262cc47307c1315e21784230e8931561728c53892206aa628c0ff01d5313e272831a989b088c1264bbb8592127a4e3c2d7034919ce11280ea8cd3014c03d44bb89760c32331c491034d197624581a68cab0154197462f80aa18ba329c9c708c5193e1c2830c8c8f13842874247848e0f7a322c4eb0635190e04d80188c7b122c0d5419188ea064231dc50703a518c628683328c5f13fc199412182a204820ebc1b303ad146628c8ad68bdb0e945dd418b82fe062a0cdc181033506860c081a0837706bc0dd418d82fe0632185c2f906150c4617c8310834706040d1419f8302067a0cec18103390ca617d8328864b0bec19245e78bda179a2edc5ed0bb5174e2f685d28c3318f430c460d8c7a18ea2f5c63d0c1916ee2f585ba800718c4001460b8c9e182a302c64f0c09180e32e86028bbf19742ef45a98cd216a2304c6690c11189633986248bc319cc2f0462d8c8e195230bc6530c2d16f633185bc897f191425f462b8c8612fa226c62f0899189e315844c8c4b)) (q (ReplayFast.packedGroup 6 0x31a1cac4710586163a1acc395072627e2185c06119010ade238858e838b131c2648018837713ac019835f063502664db8999003500861b48516803706ec0e2801b18c627ea00dc1bb013200840d984bb038a318c1eb82b70572061c156818913de0e141858303003200c401782011396267c26f801a8617265c25d89ef030e06244fb833907261c8c4ab879d00e2006215bc1c50376318c4c441c5838a27ec0108099036612ec0dd818703120adc27680310392144c00c8c0916721c2c4d7838512f50ade0108099038a06cc25d81bb05720ab41008359061614344c483b5056e01c45d143b593da27ca185c30b11ae27bc1c2898886170c2c1da8385056e01c4469833913ed0ed64f5839113e50d660c3818901aa0062194c031130d071604c85011339026619482b305720854156809904021b940e28099004212ec1ac83371352118422d845508be2e941da44bb830e0624180803300310d661ac82b9038a0ab404c82010042118422d845508be26a425d835b076b0ed44ec44bb9352118422d845508be2e9461283b583b2194a1acc09906b1071604c81c506b325fc0ec897c838b0acc15c8329042a07141568099040226cc01083b509760d641c286ed11a601c415b44bb85660ae410a83b5030e0624019801912d61bda1dac18703120ce41ac80331ad10d664c9839311650ca604c8329135206ec15682b90132080460e432985720acc4e141c5855a0ae404c82010376035626384d50a6902664d98189030e06c40108031003202644bd8189030e06c40188019175626bc22a845f070a0ce438989ab03be26dc4d6836b191a0f8204cc3031361008615c82b3031206145a18359004227d40e289ff0132085c06380d5132a0e5c3b9409996860d642f88501038a0ae415981d313a2086a010c099065200841d383b486170c2c4c24021830e06240108bab13050ed61948359076a26141a08b43037617c427084bb09ea30f44c644bb808a0c9c0f081e703d617fc4bf897d130216ec6468c0b00ce25dc0a78978876b2d0c1ac85f101320e141da81bb0a96318c4f943b586522d0c1ac85f103760ae40c382ad03122eac1008c1d0a96079c4e7432981322d0c1ac85f103760ae40c382ad031225941c2896d1756080460e8974813306ec5a183590be202646318974813306ec5a183590be2138404c83370682152c5e089f881332d0c0dd83590be2138404c81e1181a25fa185c391131902660f38b4306b217c423082b9055a116c22a845f013208043298969138a302c31489a3083e274c1fb88d881332d0c0dd83590be2138404c81e1181a276204ccb430312061c5d5801d06b2011419485fb0bfa17fc5c085bd0c2e16ec2d5809900ce07841da8391061627cc25d8992876b06240c38bab036206141da846b11ae255c452872306de11fc00c8421093606f46a4863512560a7c2e78cda86532d0c1ac85f1037607ac19444bb87ae275a194c0450312061c5d5801d10b20ca460986e7009a0c9c25d89d68dcf0e441c98c6308c20ae422d82b308aa117c0c48185042e1b9a194cc8d008a17dc2dd806703c2304c0a68187030a266c0a78157134a277411f814513c60fac27b832890b300740f089d510b217cc2df85ab13220f5c2a589e890b306240c38bab061627922f8c98912e227ec4fb89fd008a0d0400e8187030606240f389cb03622eac1b889ef10b2234c3898019007606f44cf892501e2019c2f8830a93fb061c0c4838513de2eac4b7c1e713950d664db81bb09c20d64286851086b32f4c27f8303030e115422f818912de06c45d58019007630a41ac83e092df06ec5e9896f0a3a138415c82ad13f925be6158b4312de25d62a58974985706ec5e984e1030e115422f818903c207ac4b489d51756323464183e093db152c4f64c298c8e06ea612c9db13ae0e144694bd392e2277e0f089de968726644db49e783d6279a4ccc1bb05720ab42708b43040214440c481871756144c01d8c8713312e7e27e859e9387085c4e14983803a008c4c14b7589c230dc29a49c583ce07ac4e24b438a6e06ea0e2c1bb18c60712010c021003a25f20e2c1bb168625c428e81e103ce07ac4ef89cb13ce06cc28384ed130e071400584d8968726dc27d81bb055a0ae410084ed0a2127f6100853893e30ae41598189030a031c5cf825493c313b461e49d181b62dd24e6c39718510ca60228328939314745e949bd88aa117c122c3e1030e060c22a845f048a04524cecc1f0375144e0c3818918490ade1c28766837726ec289845508be06ec15b867f806600bc1f045ab8106025a15bc2b712cd06ee15682b9040e144c33f82b712ce26f401989af005e136c1c4801b037615344ce41bb990e267a00dc01b00e21d9a00dc9c90062060c412801b139a1f4c07883110bee16ac0dd89ca939b01bc3b349c9806600bc5a1898a937b2594019802f131213ec4c5899906d62d024ccc45508be0f824c5c45508be0f9a15bc97b136e079c15b806312d2325c33f42b783d619fc27d8c8907ae018c4e2862913a60adc6438c2b139215dc4e842b7855a0ae410380d514fe0e1c3b341c5856e117c31481c50ab125ce23f8d488dcf031c4cc467f8a9226f2289c2ad0572081c4c38513055a0ae410381870566062437686e70436085c0d980190cfe25cc2a4898c92e70e244f0467f8602) (q (ReplayFast.packedGroup 6 0x145c56d462988ee0b3c0538628996f0d9c61745918582164264bc66712ed2ca65938caf1651320e29788da93c3278410044bb837212ea640c4c30ac9317e293820498a715cc60045578aae0f3c1164b4d924609f449b4233844208ca4eac2c112ed09662388b4c83970b7c4ea419b85a2178459d82590336072c058821484630b0c118420f879a0f2c116408b841e022a624c0af180e128430b4c45842a072c12c4c43839a085261bc1ef16ba080c01bc0371857139c0e44c2980620722612c4e30a2213342b24bed89ce08125a6cbed16b108c62e78667169a08c45a44c1d8a02265a5b3c2c308e2173c3338b66982700bc08a497985a225e2608c4c10ac92d9e25e8b670b1d13ce01f84f28bc7047c241825b0bc6067a5f8c4e30ac92fb633785b10c9d2f9e004800f00ed08d6238823497cb081c1018bd3806e31f25e0c357082d092e01b803504952ebe27583729303150c4c04bab8436085c02c8bd8974b09ac0cb44f189e200c412543fd888e0ff2128c4e709c60942456c11d023222b25cfc4d3099615d20e0c1c104a106d60da81b3042d2e1e246859e89e3092c27881c6827704ec09a801896a72d0c5a7c05d04292d0e10d82150a0e3022292c0050189022e0458524950b0f3c23145d98bb2172c0ae47298e521cb400c44f1849613c412742dd84460b72502c0570285280e16b81aa93ef0b5c5b0438f871e27dc50949ff89f62e7a17ac48305e927f60278053042927ee0978be693f30a2c3fe47f385020a2c3f949f783c22bca4fac2c3169927ce111827093970b0c23889ca93df10ac2c349ed8352015c0d549eb805a01da194cbc9065127a615a8200871f2a3c0f18a1886f30de41c749e780a205222d2c1bf0b49279610d82150a0e278e0298c0889b30b8c26c49df85c22d3a088c4770221277623683870b1d276e69d8b85039e017420d49d98b462a924ebc2b504a527562b9859e89b315142a184d893a70b8c2a282170a17142c0cb49a185ca12444d049d18a7a159c0cb49cf82d206a20dbc1b71335272e2c78b69097927160f982ba825304a462249c3809e01ea4dec2e50162314a4d6c43707922fc24d4c187044a2d3a4a0c471058626a40c540c1818225024d5c5a3180d26a65b48b48934f01740e949a589222d124d1c485176d26860eb805918a5267e2608bae9013202408f87c8928302fc00c40e9835203a40a448958fe6250408d8894933b11b423888609337089400c44d985962d3c5af822709b125fe2b8897e9333085c10d899780b230224cac2bb046e08024c9c2270575264626284c10ae926161658984931f06a40d58057018926360098148931714bc56f437786ee310c1b6498980a6073a0fcc08b03f1261e0de8204930b080c4c1c2370575065e24882e50b3d044608881969303151426c497f8ada1362329c4770ca525f6076855b07c90b7616e82ba91670b344594979823e120c0cf49778a5e34aa4bac091032925c60f7864092df170c68c496d830635924b5c3c91a8125a61d28d5892cf120c6b3464f857e336a012c0250c9d25960738c5e878f0bfc1e344bd858612f2492c34918212436014841c91b301445f248d3859e32da459c47716a5102618184088c7b0b5c31e48598592064a2dec3030b7918c603086308e170b5c6a746f788ce0ec424e46ed891610fc25946e788d60afc217849b0c2a358a372cba716a20802329c49f032a021c5c74629821e065a2fec2c308e2173c333818b19de2d222e1c0a51a5d0bd617a819e8b830b340c945b9842e086c0438cec8b4b0b2c66a824c897b11c40c644bb8abe08ca22acd5307f50c9e02b80c6838b013c0e240b3935e26d419d89b0803b2e1c2c7401b937612ec00d89df12de07fc04c80610976006c4b781ff0132279c4ef805900ba0ae422d82b308be27dc4d389970166007422a821b083e194c50240b393ee13b41cb8c3d1405007625d89df0a0e279c5d981e713ee265c4d389cb05f6011427681ff01322624002801d01060724120899f029e037405985c10b8616942fe85b9097a0c9c03389ef066e2e9a25dcc1f09c22a1a0ffc03703fd115615c82b317da340c314435989c2318c194cc150b3d034e01a80d28037006c4b3424582c201da0ffc4ed03fe071a00dc9b70036304c4d5401b8036077c4d641c58192026200dc1c5003626dc28b80730a26307a0e2c01b00da26dc2708c6316da0acc22d859e8037115422f801b038a014c02889a503b2269c4d18c8d05e617fc1f341c58036061c0c28099005a01f42898245065226840a2814304d60712194c9a91766269a122c1ff0651071622d845f06b60dac20a401b8036001401680988377061c0c481c4803709141ac801b00a626a461a89bc80370d6412281bb00fa01dc00d80c9097626a41b589bc8977144c15c82b303a6086c63189b686b309140dd835900fa12ec0d9896a86b313ac08b82b908b60acc22f804f00a6015410a896b1352318c5b6841f150a07644ed898f13b2278c1ac865387ee2432122c4ed039209142ff89b68c2f140c2a345ff86c6145a122c24105e6262a0ddc1bb019e02640358517136d06ee0dd845508be01fc1b38244880f13c420340ab85720ab40c18189015202ac01b8202864f0cf419345f1819e00b403d45bd830e06240d98061003114362738c8288c3001406343b580b2) (ReplayFast.packedGroup 6 0xcdc03c802709aa131c18182f706021b4433a80b318320c4429986c50d9214bc1bd847d166e2abc55d89b9143618cc31a863900461894333864d0b12153c26e841d0aa613d429f85d08623009c03c86d10622135426380cf0a661b14364847d1ab21ac415e8b5d0d690c4603c83bc860b0b840d540b3875a1b2203cc02709aa131c059807908ea14cc362852f158a02161d386c880f3009c03c80851ae902ce0138079010a02cc06e86c48167009c03c808509aa131c299852f0165037623a8d7481670c4456f408589aa131c0058301002a060c4d786c1010a0edc05486c50a6625ec1c489ba810b116c29d407986060c0403c402786060c04042802700f301e406e80b313620ce404b40dd81ba0c14183831109b61294255846289b70c0c2f58a6686230c1418384a7046312b423140dd80f20c0c55f869f0676025c56940799aee0c0c1808ab3154e26bc19f8d7d1555009e04283010bd62ab404286a30bd61be419e833b158628640138091019e12f42e78635088a1a2a013c0850df21a8c2f5833706762b3419e8a190e2e2a7c00b80110016005452580270e360c446178bc300f2297c536814d01ba08c431a84450e5108c611885c50e450c4604286f90d4617ac19e8a19158603345288a4b0e36009c19d85ab0b7e17cc39186350c96111439a83970a9e136c18847238cce2d2426e83108e37135426383890a662b5238bc0110016359a37cc0850dbf17ac1818ab88d47021435186db86060c04556833915711a8e2f580848d3f0c0c1808ab306722afa2f5c337099e131c287444b96d227d2186c4710bd60e5204bcd71136635f456540858e2e021421e8940810b002c00b80150022020c39484d5099e131c299852f0a222b52041c0830896021431a85cf0cce12f41c48394810b35cc38b8471088a127423c847f08f611f418183070dbe1cc421786a2810735cc38b84710db6112c6b9871708e205fc18086330c6a18dc2fa85cf0cce16b44fa84bd072a00a4186871b0be6108422084350b7e1a7c393847b0e46025c04180850736189414583f30b09112e6b98d771a1e35b42d1844b1ae61c5c23886db0c6a1bbc5e986f88d472d7c35146db893a11e436d444b858611c46ac89770a5e112c2f546db86060c1c222849d19c210bc23f87270d3e2d7c36d4d779aee35b418084a7095a26bc5ab4d0f9ae61cd41618471002e004400580151a1e1ca26bbc301155135ce38b8d771ae61c7c6bd872c9afb12ac2528b569af735e433785b1097a0e1c26a84c7060214cc5574d79858625da178c2c505e135de38b8d771ae61c7c3964d73887a354a60cc301060630626a9c30307460c0460cc36d13bb133c263851092fb0b0c2e7866713ba12f238fc3ad07621c8a38dc5cf0cce25f238bcd530e3e1c6c2388c190c6a35cc24e87138e260e9438b4d77870a0e0c4e54b6996d20e526a9c71b12830c0418384731aa60f842ad80ed1281354e18083071aa51c6e389871b0586135426385330a5e35644dd871f1aea12ac56f4d7589122d5a38dcd770e3610cc6ba4d7789021c5a6b8c4af138235c26bac71f1ae711f438b4d71894612a45ab4d6d86022aca60cc6670b9e0c044becb4912fa27d2131c2631831147628e8521043530ee0298c3a861b136c1864a679ada2b321f8cd7114ce0fc455e4d7187de0fb45394d6f87c2341c1f1495787620eb44ab4d6d95860cfc55c4d6b88e612c26b4c635166d359e0b8807c848b0144122430d804e0c32645c03b19150c361c4830c9acb12a42024d6389de2cf26acc3b10a5e007211dc2c9031d038e11d80e281a700bc0694bd3858e2d9a30fc48b05ae06a22ecc119176e09ec2ec424384862f4a1f4c051005e0fa2201c61f0805354e23983de915b0b244564d49885e11126a3c11905a2260a59ec47308662cf267cc471092e2df45a44bcf93ea2f3c0cf459985c6166227fc4ff0659335e28b8ac2993311ec211849a83a307440e784c1193127c65e889f0933b11a44ce46ed88e61bb257ac2bf1ac516e615c801b0a4e0ab410341b5836a16e22d9c2cf19f1082602b820882430be4090401d88d200722d2c1d915e9102e27185a48667102c1994561801a0014056455981ee16ca113c2270ac21562199c05f066517562ea849c98ff2c2c5204c7988ba114c1f14c61858a2f52628c2b504462662088c2cd022108961e6822485bb061416e4bdd8bfa18d2585cb0b067a2c5a2d9c3cf17b9093627184e70499067623f85b3033908961128c5097bb089463c4249974e0922579c10b02e909261f0824907bd104e0cb82e5082606a2575c2df0b3d2b961658cd6945f015463f45d58baa067a4c1c47f1a8e067a11ec23d1305288e1118c6083c705d4120817a83b7078c51181db03d228a2511caf303ba28ba0f1caeb15ca078c51149d789ce138c5ee8205040600d44eb4b5f825a10ec20b49f380ae01644f9499b96be266c15d4d4188fe18920d0c49d0baa0682695c42f0b09346623d83f8931b00344c64d0388ee234a1fec3fd16e5317e103803b19e9225602e8416856f0b0c2e78667097a0adc0488c5e846b157c11a425d8576097410a4809901222525f3c5450ae925ae23b896a915b11dc0ca4809915a2022292c0070a49279e5f389e699df00c403b4ced83b629fa2f1c2d10bc5336e0bf81811039066e08c819a99ab)))) (q (q (ReplayFast.packedGroup 6 0x240028148944b061c26785b894030f0462c49f38a5e272a353c48d0d4d16ce2e185b293bf06144ef431186860c42353c13318a50916017824485a710cc353427385a609ca0b6c36b02d927c602d89f093bb139c61449c986ae3102074c9ed01d1097616d825c93730abc62844138922104a205c4e1081526c62d18bb893370f341f044d7859e135a4c1c11f14e926061db844317b525fe0ec8af692f705940b8841892e716b42c0496f96fa326235fc47d09351a7e23f842f0c4f11a424d44d1936e0aea1afc35f06ce0f92264c6270d3d06c626884c9036606c42888bc48c4f079c0ec8a2a83bb286454781dd150508ae0c0848506f6189a062c6bf1515027e16d81ef0436060c16782bb045208ac062809f014e00624abc3a7073d1e661d98798928314bc3b34801875a0ec44004735968602a6006800501511c7e08f827d0ad20b445a54713863e2c6a37dc11b084a260a36dc2e1017a0692362c425093508e611c8298806b0b2423a8ca7006a127a2eac1ab13da175201ac61f006a18f2062c1ef042a2d7406282008d8312242d082d90b351aee23a8d308d6b01cc0368018806b021c01a800a8d6306ac356c2a703291a9e2438c468d1f288c2ba468b8a3e1a1e044837e8017002c59f41b7801606da329c00b133504ee005813a8253002c094464380162602060c00b0181136600584d88bd7002c4bf45d58016194a0dac00b0369165e0058d608b17002c5c644d580162e3a267c00b1a25131e005896e8413002c10443f780162f5a00cc00b00310dc65d184cb06fd0c1606689c2860719942c543018cde16c457a42f7997a105a125cbeb07c1075629788ba82db014c0b641af8a02278a0cec00b05b607bc1118211135206242dc824b003227cc621412b85b22e1a08ac00b0142190a069c00b01a6006404d8114818b002c27689c8818700245fc40838766255a03cca1903c22a3a013c3f7156d008e0d784df0056347200bc0bd025500562478084802312242cb400b80f2002c2d184cf098e144456d400b802a002c008401586e211a417b400b85b2133c263800b002e2d8428881c91789004600a801100461ab2008c3011a060042011c08306e20bdc16c801500461a3c2178d47018a02c4061848d0b3e15cc01386ba818b0c040118be10d69030e0ce80270ba90056008872d0d6a1354263853305ae0c0400882c705d6131c052823b19160812008c0c306020b1c26a84c70022005462a80c50a66075462540c380460c0400a801101862f841b882f70d0e0c0c1de8a4f158e0c1455a430785a60c1a139c28d04e517162178096802f0c0401184cf002e0b540f781c51331005e00b801100160054500453985aa2dba26bc0a5040112ae08c80b28603009c18086b0860f0a3413a430188ee0c0418384ab09ae0f7a255c4ab0bd6171426384d50a720d9456a467996e6108c67346158abe33e22f5c4ab06e20ee229ac42f0935136e1648c688957277426a84c70a6a020c2e28b248107020c1b8c0230b4d0c161cb86fa85db079c0ec8a2883ab0b5c0c284c7001607bc1018985039107161488c4a81bb02c44b940d5858a0bb204bc5eb15e9021605e83048047021417b871f0045021601180dd004e021436240838e3e0bda011c02301aa020c2e28ade8047035404b8083004616540e284ab0b45035604180d4838b2d5c2e289ba812f071426d80838106025c0e2c2d9030611dc5ab85951705025e041809701ba1354267854705c60b3c0c184d5098e0ef429986a6812f020c06e81c48107185404b8083038b168c56540838d160b8c30a80970cf2133c26383030602020c0e2851106e1071616381ef098e002c0ea80c9038a0804625823d0391075616389b303a9020e17b84cf098e143c36d80828d17135426785468c2b135426786790a8e0b8c04b868b0c291a9e0f784cf098e004400586a68c2b135426385330c2a07bc26784c70022002c16386a7840e080c0658c710429020e04186c08d17008c1dc8365136d025e04b80228cf3009c33c44db804e1ac20eac4dd03aa312a0a1c2c905d5008e03c82f709b6008c6a98712804725040a189b500f20ee4569859500462d5a0a1c079099e25041dc84c70d1601e41de82f70606005c00883070e6a03343538c55091a105420b85730285250626784c71832143c5614735877a1cc603a83b88e5b02f462a449988d6126236dc6db15851a3e013868e8d0f0eb434346b5804e1ad2394c60b0c711c9e04889688e470e9424e46ad804e1ab238dc4970e2f336431a46bf83ba29fa30ac0270d7d126624c861515e91be616f84910352301c13580808d4f10bc21186a68ddf0e9c1bd8cba8dbf0244368c3a71a3d15961de8ac489af131c26b88b30ac90bde4ee84c709aa14cc17b8ad485db0a3417646cd83ce29da127c2c5049d1b262a381968d470b946a745e3844209f42b485e28d3f2b9c0f08a248d170c0c180851106e519d664b8634849f088c146824e84e3088c14682d304e117ae30a84448bab1a3c366811b0d5903760c180dc8ba3168469845c58a5e1bba2c4c3f114d5154e24384168a7f123420b44f585ae326a26ec2d51795136e26d83010bd62ab226dc4db06761b7a26dc337099e131c28a8acc894b2c2c1a1834916010e26246846286230cec51942f78a5e1cb2059c47f05a21752011c47708ca) (ReplayFast.packedGroup 6 0x65436b8c0518aa045c058845487070d141f4419583660d143878483006a1c1c21481950c4218141c1870c868b0d4423981b305fe0bec17e84890b4e1b042d0853d0ace12d425983a3084210fc1a28181073a0e4c242838b07321b2c30884710b510e760c086a50d1a120c2388354872716842398489096a12cc210834503661cbc363847103bd0d162d3853d036600d41a287190dc218f405883930e5d0d161d186c10ace169c29e834507170bfc17d82fd09020e646a883f8868b1b042b386dd006a0bfc17d861f022e0ffc31086050e2a0e8c1a2435585fe0bec1aa43518b421aec23a8c39094611d45dd8ca903060d442d3434d88da091a0d9c43303650d1617c82fb069906ce0d9838b068a1b5a1c5c03503660e721a2c1b3006a1c1c17c82ff05fa06041a284650e120ebc297838b0c0e1894242870c868b06cc01a8707090e12c41d1834508621a641f4c70904161af45cb86ea87a727d42388c5c868b0be417d8344873b1c1c24382e507221a8c1ce84310d31091e17f82fb048d0e7617c82fb162e2bfc27289ff0a1d0e4e17d82fd07560e0c1ce85f50c010e4662a8bd108250e164e8839887070be417d83ab06990086243802086c30cb419784c1000a0c6a1aec4170a1209521aac12919290d4664983d2868b2aac5668351156d0c961d3839884170be417e819c83630c546ae4035841600d417c82fd03620e8c0ce8682848f04a430e83fa84170edc0d8c20b0362091c33d4035836200d433d86ab19f61b4a01ac325006a091433b432583621a0436b8245876e082e245853a836306c41db868303620edc1d18245041506c60d8843d096d067e0c082ff05fa11342ed819e83bf060417f82fd090610ac2d4861d032906c60ef84850361077e2d081df0746082c384426d8a4e2dda123c3b703bd0916242868484170604104c2f905fe0bf423686250c0e342a0ffc07502e907a62b9841a82f301d40bc41df88e610f45f441b788da1b0a0d9c5a1198106c62d0870c833b14bc186419585fe0bec08d83fa82db123c678415b887a12ca0aac1fb047904ee21787f882530bf417f85a8803b0b0c00e4121850609f43f2411583ea023a070c2cf0329034e0d88a24818306c435a409f8362027a03bc1b10ba900d60d8803480cf06c40ce405983620452005c1b10015014e0d8813a809f06c4094404d8362190a025c1b1018101260d885ea808f06c42cb40458362162a021c1b109a901060d884ce803306c400c402f83ce28b2016c1e1144d00ae234842d08fa0ea438d40298a4e272a012c2cb144500861e484330831007e0de81b680032b6400f8a950052009450f8001186a2b42000c00114c632340154001804a287c00080211591000664484fb15c2009450f8c6b157a17a400f8a9500022ac41c8804d0bf62e040ef863a80572a8c648804880530764544402594a2007e0158025143e0004558801f14c600a40168a55008200bc2fb85bb00ce079c19e834915122af42868ad0805f00bc0128325143d00b6017802b004a287c0008ab1003e298c0148c85157a0cf4022802c805f2b24012802f1546287c0f48bf7151100be0128a1f181629cc021800115620d1c015801f14c600a4016c0670b6e2e044868a4e8057009450f801f14c605540a78aa3181629ca012c0011562007c5318029137e31dc544802b005a008452a8a4d1592000455883850b56035c2df81e50be62a8c01284f9068a2b42016c50107ae2b842a58ac906d2191c2a48adc8057000455889bf18ee2a2426f8053176214044f182db04ae007c531802d008e00ac1eb820b019206d4636866900ee2af419b836b024a2b44539804b005d011e1b485f0805729540168053159200ac0238c2d1579011e539804700022ac44df8c771512137c28089e304ae014c00f8a63063a0ce40178ad106d6359c02c402f87e20482015c9bf18ee2a24605804e803f14040d98001137e00ac1f5815b003e287c0b6805313c600bc3178ad117620b6c1f880e102c2091446c826d003208240d581f508ae113c22c82bb011e091c06941df87060e1456e81ff1499056e01581df143e0d741b2835502b62b421aeca2b03be287c01583eb0c62056e1f88c0b02b5077e01583eb02da0da43178ad107d20fc2015c1df191a2a2401581e7143e0da461d432580022ac46438c0f15a22494571402b9592000455881df191a2a240158c0b14e6007c50f8c3b066e0d6c55e804b06ba29541c983250bf62e0420e8a4e86bb0f5c2a58ae0803f077c646801e83bf016450f815b83d62a8a02cc9bf18ee0162027c1e5154500060278a1f15b200042e48a948003000456c81d9151232340ef8aa2809f000456c83d903ce2a246468ad115460f74024c57d15c5000656c86ad00022b241ae85ff174e287c00fc1e7151100060278a55009213945318393000213ec28a831d137e0cdc1b18361143e2b4400f81e102ae2a5403385b5178e0c941f8805d181631cc02ccaa303ca2a22000c04f14aa298c5708059066e0d8c1b089cd143e2b4400081570bf1016602783a314aa0e4c0ad8a95043207643b98a8901b20d8c5d3404f9496013c02c8a51143d292e5258a890bfe287c4df8c7314a3078454a4a4f981e2b8a525c1d9152a17240f38a1e9457321c56846ad86a22af232dc4690abe196c5b941a5834e069422786ac9453)) (q (ReplayFast.packedGroup 6 0x6c65b38634835b212c3278916832b11a438b869e821f34cc0e7805d138d010e3ca810f00861e9c23e87a280871e54021810f0f4d010e3ca80430eba12441a284690ea61da43d18b37075a18d400e85cf0a4e12f4048879516ee1dd20bccb3702532d9431a4087858a088c1468bdc8087010c04387a70f2a043e3b485a119e61dd2043c0870ea61e540c1877508d21da442c874518ae1a7c6a386350f16199c1088b730f05021e1618d590f3d010e24287a2806b0bf417d8043006a05e4211810f0e5e021c0588b93074a1c92043cc55010d043e0bc8087006a10bc172810f00860bec17e8129032a2e4c05881ad0d31065601a83ad025300d40bc842f010e0b946a786a081fb142407e4087810e1b5c087c195008600d4235817f05fe0bf40878c6708f611f4094870b0e5d04a601a804308d60bfc17e817f021e0a8c633410f832a021c021803508d605fc0d8870b0dba11f40948635021d06c60d8803500861c940d9820a8363108c01a419f88fa35620cac043006a11ac0bf819508fa04a46b4419582f200d421786a082f300d4021846b05fe0bf40bf8c67006a11f4390803500860ec41054087808600d4235834d008605fc17e82ff006a11ac23f86190cde021c0bc855b1691021e01a847f01da021a0bcc0430586010c01a846b08fe0bf417f817f0c3219bc1ca8043006a11ac23f82fd05fe05fc22685d3031a04a431a849d0c3219bc1c38709032a0b44381824f02f10656021803508d611fc17e82ff02fe11342e9818b0c3219bc210819f022e054434e8177052605e65ac86fe82db11040bc40fd97120cd402d8662810f010c0bf82ff05fa0f4a01ac16d008611c401a80870e6e06c435481df0dc61ccc240819501f906c601a80870e6e06dc0d88704836f00d40438737134a1b8c24180350d120a44021847102fe00d417f82fd0c4a199407e8117036e159c1aa8421084e05ec03a871c836f010c2388035060e2dcc38040fd808611c417e82ff02fe189433282c301fa091c2bb858c836315a40d886e30906047c07e41b1806a30143998117090203f6021847102fe0bfc17d82fd0805021e01a804308e205fc17f82fd0d1203f433286250e66123401a8485010d03f602182c3006a25dc39540878dc6021437e404381fa00d4367808700861cdc21581b10d51010e01a80fd0d9e010c0d8c8590e21010e01a80fd00861b8c399848503021cac1d38208808703f401a80870d5210c438e848d0d9e060c23b83c908c606c40218007011a06da0d8c48d177905b601a871081fb11a407e86c7075a03f40b68b370a7a18cc35985f505c6096c05880fd17161aba0b6c3ad0541010e23b813d008e010c0d840fd810e05b423b842f01fa127c167869281fb22cc234842105fe0bf434a842d08462dcc34d86a50cca03f434881811a810a8659b860f054105b604383830ab605b423482f9172e064c6a282bd01221634336860b0bda1bc21c1c42310b226b438742a388fe11f436e416d90b21c22087c7230db103f624783c901fa043c0db896d008e0064195816c836f123c1e484770306069c3588c3f008d06ce1d2872e810f06dc0d98035010e1cdc38782a307261b82043c38d05460e341f48383180a31542098087008e029c33e4413984e123417289ed18aa0f244b680428707301409e813718aa016405a838287d319ec36c86dd08d211f41d284970c6a1b4c33380a516e6044436a438d806a1c4422a8035091a0b641f486e303020bfc17e88b30e022dcc332838d0c490fa61648076871b121439942a185f60bf423e839881f70f3c09b80fb0ce506de0db80350d9e0a84355834d88fe0d32151c47f07d10a8636382a1006a0eb436742a1806a1b3c22286330bea315405886c704b70bec17e847d073506ce01a82ff05f606cc1c686cf08f6104c3558491180a2d1408b86b907f6116431182a10546179c2b4828104b5104e1c686bd05b2060420980350d9e11ec0d982ff05fa116408b811f0d720a441aa86250ace199413a8b730d6d11661c68413006a1b3c23d8246882706dc1c6c1b308261154082846508f61a0c22c82f905fa125c31a867d0c120b3c69c838c88cb00d43444459874a1a12209c1b3172e35142098455806a11a4236872a882700d4379847b069a104a20ec125025e01620d2c3f90349104e050809b014a0e8436943f9817202d400c43e983020bf417f846918cd0e860278c04836706cc01a86a908d200d435482fb05fe0e842b38d1916f618dc23d8497075a1a821d0c3eb08261a5c1f48117028e0b941d043e9806a1aa423d82ff05f60fe41fd811f07d1104e01a86a908f60b7c1d08195069a1a421fcc2ff05fa18742d4818107d3301434843a1806a1aa423d82ff05f60bf41fd82470c4206042d786910922065c0d5853d01620e84350438b817235321a6c2ff05fa060463341b38716046c0d981950d5506ce1c5811b069a06cc08b8c050dad0e76234896f16e506ce08d847b05f20bf40ca86d908ee119c5bc80910366126c394838c872712441a2438b869a0bec17f847b07f62dec31b8626869b00d4367838b0dc60604241811b006a0d34395438b806a12441728077059e1bca1c1c043184d0d1616482d700ed06ce01a86e3074a1b720cac117180900d61a2870d068a06cc38780350e0e0bfc17d82fd09020eac1c186990852) (q (ReplayFast.packedGroup 6 0x14bc41c829f0036037412e42b7885e08ee1d8844483d301042c840478592029426b8c5f047500d60238035018a22c209bc64f117502862b183e4806b011c01a87dd120e11f41d68d490c6618d459d866703d223d40508bb710f9028616c848d035213d409b83f90cce34dc47488b1014206f415b883283d315cc2ed8d3703d223a213ac3ad1149069e3738816827323a43278832808f0ec40234111812222b2023c047018a1d8206fc0c508ce1cec6a486350c12199c6bc8d370e961d8c1e4847702220dbc1c44047806a011c164813901be0b5c247807681bf340c43340478a5600d409c81a707d6037c6ab89a105ae123c0d484f5016a011c0388435085e18120d3c80d0586069a0a0c4f712ed04e6233847f093a18d43338139085e04344598140827314ac01a8139091a0b641c685fb0bd22b0c1b585c88283073c3ec4139806a176c29e8573091a119c23f849d0c6a199c31985f5030214ac296837b097e0e64058831d0a62050409c8c670782105413a805901a20d9c06b42758ae6176c13a80348a6315cc20d452d839e2ce447540df81be1f7a283cb73111113de16184f684eb0e7c0f4c2d9051a07a413a8507134d07062b18113038114ae24985170a530ee456144f78582203a1e3cd790f550e7e2338d790b5d0d3623e84670e450a8e062804284c3312c0f782d50b720b1c4ca40678596019a128c0c50ecd072e0788bce806b00d404ac3ad0762252a001c4bd072a0254049852b0a62000a0d5c0a50221069e6ac847d10fd04ee0f881f306fd03ce3fb8bb7126500d607988fb11fa21e423f8467093a18cc2fa848d0fb62cec5db88f1039614f41bd8399085e15cc31b85ad0c7219341f5853d0fb61bd400084f70516161c2a785510a5a14a401a856a821b35e43d640df81be1eb2079c1a7021a04ec22286350cce34dc079891e834f04344a588530276069622282c30ce9043647d8469021904c669b883a821b11f424985a3015e1c8c29e86330bea26f41cf40f3814215da06fc17f06f611f423387230c6618d431285cf0cce12f44fa8b731692025406f80f30aba171c1e340fb808e06a2050c48f01f60434050809b07f2011c0d3410d891e03ec08681a5008e0fe4098410d859a04340c7413183560ac409886b0838b094428840c58aee031413081c504c215dc38582c7018a312c69682d503de0bfc21b8859069a0d52130c2610aee031463088b3051a0b5416382a303de124c1de84df136608f4100834d869a1cd2151c577018a0b541308c6103de124c0c289d3130a0ef426f8c1f158509862f68573091a15dc24980c5077a137c4d982610546183e21a8bfe8bdb15dc2f680c48bd7164c4cc40ab803602ac2dc45d58a7a153a1dfcd370ed90c2e69b8756826717ac03c40c58aee0c2c246843702660efc16c8493077a137c56189ff0a22139c18984e3018a17540b583e4877f124c3cc83bf0ee210b45604601858635622d2c5a514fd0c2e300830b0aee12341c681cb0ae6141c4d38d5e883710d420d4605951a078450b46018aee0b1c2468601086a18142da8cef13d60e0c5e2460589260ef426f85c88c03145c03f80788bf72a3456681d913fe322454045f9974e1b9410145f783c22bda2f9c1e715e103160628a14873f11f41cf44e987ee0802129c4e904a5107e2468593083d027e26e81cd013d17c62348d468bdb0a6462540ab8a4e02aa130cc4b03de0b1c13082a304ba098c6af8bd10a7117ae6778bc48bd30d9c1b2807883d315cc13941338616276c09981e88bcf13845f645dd856a03ac1fb44d5982e13522edc48d039517565458ced1535172650a81e1151516fe046821c8b770b5c3858d570b6f0a641754037852600da26ac4d50a8d16d6028805519e116be5b9882a87c7081c2c885328497092c1f141d7891a075c5c288948b570f741b9415983de0b1c67b8b768297052c5048a1302b2285a18bc3170b2d16a62608a868aaf117c2ab451d85aa07bc1638b770b221474299459d830e17722cbccb50409164610384ed0401155e2ab82ba8b1b10dc678458b96e216422bbc4930b46124c1de84df1595152e1e4841500be2ffa29dc47d06f60e941cd435d98aa04b4247835d17e5145614e8aa48a1f0c541b9450d8066191227dc187150913e6019803d02e9137e1d683b10f3913560f98206899f07bc60d41db974e13940ed44bf88fa255a232c4c1098a130c1168bbe834311fc0d044558a461136046837e82432ee422a81210899116630b859c88ab2ee414b8aa488a7124c4d8427787ae09da226c7ef0512244a209c45118f509de1118276880730ac279837287d30fdc04743d389e631f41ef413188a6023a093c131024d0e366828d3b02550e1e29e856702550de61ac8c36824f049c00c436f81220de2195c32b06dd0e0e100820509c232ca017c02f15d10db615f818c86ab07bc1638b77040213b464584f307c90d360548bd885ff32bc5f242fd8b421bb217dc43f1ad506de23f81b68007000c17d4101850e161a053c101014e08ea17cc0eb003100d631682f8804700d401142fb806a12fa17cc0350c55000e01a8002857b0c541f242a385aa0b1c0f78c2318950a8623984b484b70db42848376849f11c43274247935208440a4420b88fa201a104c9930d1d077e12c892c839f0b046ac41b788fa22aa0d9cb731085) (ReplayFast.packedGroup 6 0x172c0d9818509221cb44d08c0505d627b408b827912ca057c4e2806300f212444ff86610d9106ce0d68035028e109424981b3023a08ea0d9c467084a11ec24d86350cce06cc37d829f1a3508ee1d88a6914d60ee41b28a6c836735e440841ad806a06cc39681ac836700d4217823b026a18d20d6c1b3034a206a04bc13108ce00d40d68097059e097c2128d030f0e351c3ac826785ca124403b425f8716025a0d3c467034e12aa0d6c13104be06b413380470726119c23d8425093618d4333830b13aa1d5a133c1ad04ce1cb40e6c46708f6073429841ad806a010c39681b7008e119c37b86330c6a2cec2e781ad176e107a12fc03506ce0c04681825e86cf00d429583018086340c09a863506ce11f4497825910c504d633381348283206c4458301028106ce23f84988263124c09881b304ef08444e080dd0b4506ce09881b304ee06ac3b74277836600d447f8467084a11ec24d86350cce35e441741bf85960b740f882df044606144e281bf037a0124029819704ee198a185c47b08ce073637d829f1ab106ce59c8130826b35e441a413188ce00d409a81310366073423d8453039e1dea0e6c03508a6010a0d9c435013e010c058847b084a126c31986351676199c4b38393061504c601a81b3012f025c233842508f6126c31a8667026106ce09a8035036607343968266839b119c212847b093618d416384f508ce109423d849b0c6a199c3198b3b03de0b1c16f814112ce02c410a851d039a01040698229099d06ce02181b308f202140db41b386ce18d433381b284bf119c1df4135826a12fc13c82df16c504d601a813504be0e2c681839d0ef50e2e681804284bf097c233803507160efe212847b093618d433383be8717010c12fc0a5115904d601a844504be04d4133c46708f6109424d86350cce0e746bc874c826b1114212846708f6126c31a86670c6e172c09a81319af204c209ac49105be0b1c602838b05d6045c09a826704d6057c020819700c613544ff807884bf010c12f809790aa248421781a7012d097e248818505be0b1c62a8c0507160bac05a813504be099c1358053008227140cb8547098227fc2cb803100f1111629584448a63119c23d8425093618d433381408a57119c1cfc47b084a126c31a8667073d111622281b706cd111631a85cf088a222c57a881a888b119c22283a50a55111623f842f088914ae431864f125d06ce2338601036507d60fa852a89eb199c5b38d370e9912ae44e84ab126913765a782468933119c24c8119076202ca24cc6011095111647684991069107e40d864f1115086605e8b530db5069e1d2895080c334dc45e4035806a018400a87f681e70f241c44035802a00d40308790806b086400a8061092611a42d18bb9006a03cc13a8d4881e711fc29a4035802a018444c863316760054030847f01e5005603081a7002a03143e9401580c2069c01a8015008e1f4a00ac061034e1f4c0308469034e1ed401a80150f8611fc163880104a306c424e41a7806a01840d3801504a1069e0308251006a01840d38047083e0eb446b441f806a069c023806110de11fc26e842f088a18cc59d841e89bb10bc22286350cce11a459c8b731175069e0d3842f00c209d42348d4709ba10bc030846904ea11fc24d86350cce00d41d6885d16b2037449541a7806a018427a8817114a352423e8635034e0b145b3886e89eb018401a847f08d21274319863516762edc27a88470b8a24541628b67118913d606e866708d213d45b9883e89eb17145e988ba89bb0eb449d441f90de2edc46243c7922a2bd442341b5902e193c4434137826e20920d3c1a7110d01860da806109bd06d603081b484bb1d2c327876280c3018410cc48f010a00d206fc6350699018603080df0f7e037c030873901be01843dd80df00c200d402387a90f8a0b1c2978395003619b43058c4b12d208640488c4b04c20a6210cc4cf03de0b8c2ed825d175a08a405d81e983d20132088c11112d1037e06f83b1036b031424985370a5e159206fc06101be1f4401a806109ea037e400847f01be00d4233849d0c6a199c10c83c681bf119c23f80351002127431c864d008e14c406f84b918c20b8c4d481ef04c2028c02081b5017614f42a284dd17662dfc20f845f130a149c2a740df88ce11fc24e8635058e037a298c4671002127431a82c7006a037406fcb67039e1eba030c06109be01840628537128226ec06f452d92822b12295c2db15f113de16780a516ba14cc16781ef014a164226bc0b701760062229c2cf03de029431484d719ea2d72090c1cf11710186030812108a621ac23f836708fe18cc59d8bb7118104860308493024200d227ac4930243168c24681ef1382048469f82cb09b206fc10184e115b5114e0308452897f0a145f7406180c200d410cc8b305aa050c0c183c908ee22b420d8389013634a405d8bb50431011e0f7836f008d10d659c81ef008d106e16488ad17be01621b7c0a504c10d9e23385348397046416881ca834b10bc1d881a4856f11fc6ac40dd851a3182030c03500c20adc31986351676199c69b8d791016207c23f8bb71672208200ec52f003901862178c4b097207bc16382d509260adc31986351676199c5b38d3701ba09844d480a3008206d405d89fd0b26137406c805d00c2106c1dc40dd88ce203c23f8bb712ee))))) (q (q (q (ReplayFast.packedGroup 6 0xadc43b4003835a2e5c00141ad821a22ba081c223059a040c697841d037d04360018bfd0212000c2e0887908fe20bc1618d5911f50426001810d180a315405a804f049a239438588ed134a238c2b48117084623ac23e83ad08d2125c31986370c3616b40d6857f11ce156c0848441057909364fb8252821b000c3b689f70edd000e001803508d2018c3ee820b1002093424b86351166199c08642678cbe1612001c7d9000623a201fc03f062d09862668c1081fb03f462d819684bf12441728661032e27fc610425d9a061f32129c49302b9093621784230fc1091e1d28496841711ec105423b8abe160c32b86590c36199c1fe421980de05ac17c41f994ba295c0a98a08807b00f418d41df800e11820eac07100d600620e6c0a3130d04ee09d8462825f04bc0928040838b01740bd41bf89e205ca0dec0b71ab506de11480f91a0106d603a844102f906ce1468223049a144460684fd04e506b62138cc882db0a540b641a7808a05d20d2c01702b906560f785b282bf10dc0ba401783de005c170821882bb168c09c414180d2006209cc49105ca312207bc0f7020e006209bc299010104d616082c30f5d04ce0de8018824311540cb40fb891e03ea088c42106e503be024859e81d300045ad8ad6813f034c00281ef0566034c2de8cfc810b027c3eb809f0e8e340c04f88050a5e02143dc801b1af219ac2ef89cb01220b0c3f182d9058e0bac13c81ef099e0984100821f09761fb204fc08519ba1f4c0428cdd0a6e16844c5408b8b2e0ad41294087828e260a042c7fd010a1ecc39f80870f7e331c3ed40878fee11b41618d790cde16c40c5866d0c1619ac2d686030cca14bc0bf80ed0ff212141bd83a71a1a189418483c108e60f9c1f0855b084210cc21e87fb0fea0c7c1a781eb0b0d021639f8cfb0fa1018e0018063010a00d4021808b0f11021604288b3010d02160018035010a253404f808b8506022a04fc00300c60214499408b88d203bc31b85ad0ad234aa042c469006a000c031808501de18dc2d6811108d203bc31a86670b9e211c1ca84bd0a4e23d40488b771189021649e842f1a8e229c24880851211021e0018087011600d409a408b813e0e4c01a80870086018c0018425073a022a043c063006a021c04f8c05131a03a2089c5690cb503a662a849105ca018c01a847701d2115411d837e813f018c001803508d2027c07786350c6e173c2d681210c9e2454088c569050634aa045c9150be2221a043c11100c600d40a38003011611ec2128087023604cc23b88d3177614dc0768a6f03aa1764462411180c6000c01a84690222109407786350b9e06d46a383c6822324f442f88a7022224b204fc1df10bd018e03188b3013e044a09ac04302670e7448e409f813e12441a28062813f018c45980350006018c04f811380c6000c47d88cb08a61e4204fc08b08d203bc31a86670c662cec04386fb12ce0a7c058858f073a075404f88e88117229c0ca892c810f0e7444340638006018c4288469006a000c031894d01de18d42e7864f123a124c2d189c111f60844465406388d20b7c0018035010e03bc31a8133030a04d4162822305ba04dc4128063011627140f881130ac6014c0248306826f0b14111828d0bf904d623480350006021c07786350cce173c090864f097a0e54048852703aa2ddc09c413388d200d40018087026604d406e8832826b088c14682c517ba03ba099c469006a000c04380ef0c6a199c2e781b50df60a7c09c8133031a02442c7826d026d04ce0018120810f11a442f8961085e096423e849b010e24b2098c2d10ad20bd2090c39d107d04761648cca822311fc0e540ef88f61b1206fc3bd136502a616582dc812f0b3c133408b858e06fc1468c6480c70b1c0df828d1899018601a80428007018c01a80610116025c46788b308ce11ec212849b0c6a199c2e786330c3617d4374882302fe0e544fa84bd12fa0e040778c67119a0f0c0548003070a1002001c3230642000a054c11707ea198c058853a811701840318097116602a4212847b006a022c233849b0c6a199c6bc874a811712440c282c505b21cb462a8c0513da02d459c8a290ca607e4045823a815300d4021872d1169025e0308063012e22cc18581a51015025e0308063006a22cc04b887280c3018c01a80a900c2233c23d812080c30e4c030846708f6109424d86350cce1824185852f0222141a030c035036e1bdc31a866700c102a60318467006a02a4021847b084a126c31a85cf04b902a603180a908ce00d4396839f0e5a04d406f88dc8153018c01a81cd0282025e23f86f70c6a199c6bc882680c704c404b80a908ce00d403180430f0e10946a38759030a0b942488c0513da2634123898e80c704cc1728185006a018c0f780bd09ba198a031c035085e04cc24882e5134223fc233847b093618dc2e5829b11e2047413f815f02ba018c07681c4826700d40a381a7053604cc447811b05162992099c11d04fe0a6c53240a991660b641658035092606b40d98185026607bc63089d313be08f44c28201077a137c4dc8c63015230242d24133806a06b40d989a1026508ee5cf8196838b0e3c4ff81c48267124416c823b13da04ca11dc2cb13fe307c4eb85108367119c021842508f6126c31a8667061635e43a441ad85b20b2c2338035035a11ec212849b0c6e) (ReplayFast.packedGroup 6 0x6d207ac3b104e902ce07a8083016600ac235816f058e34b40b6892716ce35a20b6c08302de34b4163816d08fe00ac2358b5916ce19bc31a85b1093a0db41d1809101b601bc0ac416f810600ac235816f128a246c59b82cb036105be015846b02f225120b6c083002e00ac23588a1166e18d43338b5916ce0b2c44240b382de00ac07a816d0a2e000c04182d9058e0bac15e80b30abe10dc1e481d700f22b5c1798bc482db000c0b6894482df03d4041816f057a21ec04181930d4602ca0b7c0f50926057444b40f58926145c1d985288167240c08988f2814f11040d34067851e019a015c1a101060b1c249802b098e02942e1818f014e034406d80f507720b640a1816f0b660fdc02d84030b2e0e0c5d78204805700ac04181a1057a20b40c5827d04420694233822f0056020c0d082bd058e16bc160855f022614bc332866b0cda20d42c585ad0c9a1c2c05981b9101a20c40c082d100ea0e3415284c903da0bfa0d2c02b1065062e001802b8106068415e82c703de312c0ca82d504f2062c0d2802b109214bc107801b1a6900ae0d283b108ce062c015808303420b1c15e8c4b04f206540f782210536083c1d882d510c634dc29782270cda266432685d4841f119c160855f1a6e14bc2c5866d0372182c3938200834b062c041819508d20be442e402b8106068416382bd189609e40ca80171a5a11a440888190582157c69b811300563424335881b102a03b42ef8227091a01d421d8175046609dc5d982ec8317020c0d082c7057a312c679827905aa065400b8d2d03de203c41c884108d211fc1d6883f0a5e0dec00d82bb041e06944218227091a266413b853d0b26153c4bd86490c9619442fa86090c1a0e6468686bf063a0c24210837303150696211856904ce091a0d0c083172e068423482f910a506860d2881308fe020c41d885108ce0ec437b86350c123564297829f034202c415982cb03de345400d885309b21b440488590834b020c24981a485f31c5c59b429b88fe108c14d871e81af123468a80d70b26028c04e812708310bd604e81ef04da1564020812700d2078c32040d781a21cc406b40f7851e03da086c035021906ce16281b2848f119c12341bf806a06fa16ec8010109040e2e1810284db028c13641f780c607da166c2c917a90af61638c68856f000c47742b3845e000a031c14d00c509de17183788327005c0844083856611fc041885901be064c30081cf103d064e159847f010621640c980df11762dcc337860d04ed064e2358467104902ce21683b30afe0e1c2a740838eca02cc0418423085a233c0c988c88107037c45c8d370cde1834041886b08fe232c2338d168567020c06f886f10d234dc337860d0565064e082896b0326309c18a809b024d064e08284370792064c613817702ea0aa404d806904310ad623d8467076219e2094c129093906de220817a824b04940db40b381661d920b6c8f908fe0ea40b6861485670d34438418b885a20f20b6c42d11f102ce15a882308d60acc23f80df119622e41d886f7057e18d42e7818b01da108c21688cf11921a9c46080b3022e05b215ac82308d60acc23f849b0c6a199c06f8b5911710ace041886a84ef1bdc59b88d6848f11f412340838106124c1de84df0a6e14b2096c46908f619e43a640838e5a04b445a872d021209dc234808308f619e213bcc0518aa02d4027806f025a03f439689a5088207fe12f850e825b355405c80b5008a04b421b81ff04ed0a6e67285e484ef0f241ae4253873a010a126c2870b01044e211811284230eb43c0411384fa044a083c10700e605f206fc22f0006084402480df1a5a21aa108c0490b8234b423f8823058635644654103851e040a07bc22313f603dc0fac18903e9037e39680de82cf059c60240df8926037c2d185370926137c1de8941164d037e1708b6100930a6c1178003092609dc14d822f000602ac03181ef05c600d4400820b009213dc26585431331012610880df00c601240fb824d0939084601a810d01bf0a6c055822f00060dbc03184690596012401a88010416127431986351676199c06f825312f21ec46bc87f081bf2d9c3db40ab80c608bc001829b092602ac10882b301bd02ae031829b0546012405588b303ee3264126c63316760932055c29b045e000c63081ef05aa02ac4c282cb047a08040248bab18c6018c1598493077a2b0a0eac1d506550a6e03187d100c611a4024829b19321eec3198b3b12f22ce43e7429b80c600d43ea42278a8a15bc095421b92fe2bc2109c52f0da107de23584670f6907ae63f84a5062228da0e0c341162d02f62f98a4880c317dc524405383ee086a024c21300c20fac1178003044e02bc603854318aa02f405f8c0503d60124029826b038107ae14d89e7154a07ac5104227842608bc00182e105e1013602683cb044d0ace1d887408427124c2d1822f0006315405e83bd00c6200403083eb05660a341098c0513ce1722159c22f0006124c63085a284ff28a460242738ace349a113c593044e0132030c22f00061cb403042138426142c4cb426d83de2d5207ec05f01f9094e23d87c31ab20b0c129413192f2047c59d863319c2326422384950261094e45987a8849b1efc4bc87ee828301bc0a041bf80c6200a0d6c0d719d2036a086c0630ff5000e08688e9021a000c41582c30212)) (q (ReplayFast.packedGroup 6 0x315405a814107421a8c4d2872d04be07ac01c83b901b503761d583af05b902be027872d01c1020e178813680cf0b1c0e685ba809f013c2d0804f1982331c37c85a718621b02027c083198e122c62a8c05022e019c47e88ff08e6091447c842b07560c7c24080b1030a23ec1bd839b0c262dec027840080cf019c001408398aa02d40c2848b198e019c001847317ea0f2421983b707120e4447c837f082a10c456684c316d9019e6718cc70d46315460280fd016a048c0a08083198e019c09c85a111f1020e1db808280cf1a8c03380dd198e0664057831f121103762458cc500ce0cdc3518c0501fa338c663848b03320bec21f83a3015e23d44848569084e03743894067875e30140918c55016a050466386a301fa0b94671848b0a5e04e42d0838100ce23fc18f88fc80cf2c54257806687030b942d48c17032e12844c8853280cf2c5451c8b1906922c7c0338b0282b711cc0ad418f8702063c2d088228703209429b898a86f3063c2d088250a6e14bc28b8b3286db25cc33543679542309454f41c593c60714604435d81da112a1a6c2e303de029416780b71331007e16582bb0ca6007c051834c86ab14bc2254173828205ca1a7c52f02610d3615489e88433059410c4085959a0fbc55c4003800602121a2c00310110cae0018cda8643000c641431d80062d3218bc0030fe50c5600189f88623000c3e4430b80061f5a183c0030f190c06001877685ff000c45b42f980062202176c0030fc50b760018962856b000c3d042b3800623da151c00310990a860018918853f000c49f429b800624e213fc003126d09de00188e084eb000c4af42678006255212ec0031145094e001881c84a3000c454424780062232119c003113d088e001875e8423000c3fe420f8006253a105c003129107de00188be83eb000c3c241d780061fb20e7c003124506fe00187b8836b000c3ff41b180061daa0d3c003118d069600188748343000c46f419f8006236a0c9c00311a1063e0018828831b000c42b418b8006216a0bcc00310c105be001884482db000c3aa415d8006219209ac0030f4904ce00187468263000c485412d800620da094c0031221044e001890e821b000c4ae41098006256207bc0030f3503d6001892881c3000c48240df8006235206eccdf13222db458984af162d035e21e83e4818b11dc07040b989120a8205bc1ef13c22d72027c3fb0ace0f0402781968167000c48040af920e331c45240ab80b6316a013c3f1004e000204ac0750a2d020e221825f06e901de396815c80cf27fc52c406380c62cb457d857b1669018e2bc8b2f0afa2bf2025c003050e248a024c8b300960d44024404b972e1d92024c8590006248c42c855f0006168c3d0852f0f4a0ef41d38b28807f14bc465401d80061e5a00bc00312a500560f782cb13be007c10040038006007406f82e3135201240258015002e03140f782cb092600fc0c289930b4626ac5f380ae807f005400e8049002e037c151800305c626a4025846908f6025424e8633167600fc3ac404b85960a3c0fa80f7044631944fd8132807f25e43c3401d803a00fc00a877a807f00fc2178d370abe0a2433585ad0b0d00fe00e80b3003a020c39f8015803a000c16c803f018a018c248801501ba34b44d48a0304fe012a00ac03f00c6124416382d900ee000c00a803f04220b1c062804308f611a424e80670c69018e00180631a5a02aa031c063002a084401f8003018a010c16387570e7a04c467087790c6a136c033cb67025900fe00a80630106037c3e640158166020c1ce80150085000e0318067016e0074062803f000502de0338003002e02ce062825280cf020c3e5404f88aa118a01ac655065e00ae02d80d0803b005c0318035003a11fc01581bf0092073c3f5402b80c6005c024802b002e012400e847f00c60e746ac825d026900ae1ce87e8803b005c00e8063006a1f1c23d87c30092073c3de401d8e5a013c1c9801700c6007401a820b0056073c0df404f802e012403187e5002e018c3fb82b5021900fe1ce87e08057005c03182dd006a082c0fb8678803b0acc08487bc802f00ac00b8083007e07bc0598493003a0b1c15e8ccb189634b416a82ff009e019c246843b044e155c4cc80d70b2602dc20c812701460d52033c47f08d60b0c5b38d590c6a3264496404f80560afc041803f003a34b405982c703de0bfc625846b08820d54048818d0ba619c45ac401d802e11fc0158083007e11ac00e82cb012a094200ec017005611fc04a804f003a247200bc083016600fc0338d2d002e03d462582c703de00ac23582ff0172221c444837b1af214bc33684411a220d5205cc083007e019c69680b3058e07bc17f801701ea312c13c8ccb057a00ac235844106aa0244051809d017204a40b68113114d05b61108113041e22aa094c2d5091a089c09385eb0c1d02e65b98893112219b41bd852f1971019e041803f002e07bc05980750172220c13682e31352135c0338b5308822bca05cc083007e005c44d802b16b219bc306834d113100fe01f8002809f11fc2358095025100fe01f802b08fe0afc0278d59120d013e2358178807f020c05980b9007e00ac15f887f033e21f201fc2c705b20bac15e807518aa301435180b504be013c07e816906e6028c01f40b990f208bc0598c55134a02d405c8045052a) (q (ReplayFast.packedGroup 6 0x330a063c483023610ac144823a817f168406a40b78316213c66e8378815724c414d8cdd1185014e1bf852300a5029e6b1831a81470c4c026409f816601e604f807905d9027e1808259025a340c17f4079801e0bfa033c247021e094a02dc2c7186e318c2708110801f2e5c00a8bfd001e015e16c8b62806f036c06c809d0769003e01b816b02e2003c27982f307c9003e01b80750a2e0af40078989178900de0078067172e0b1c01b805701222674096811302ce04c202bc20101b603440f880c700b6165c10285e709d60ee42208372806f003c03382bd006e03440ef8c2b03a201e201bc00f057a13cc25c82e7058e028c04e8243006e07ec0e484c50982267c02b8457089e116c15d80e307cd015e2cf8575024e015c11684d080af16740af400f80ce12e417382bd058e07bc02b80b7017e081c05181c9098226642c98595186e07bc05181c90982266404e84f3013e061c00784cf1686039c0658c01014e02ac09d825d01ea0a6c2f18274813f07bc0e484c11332135c23280d9013e0ee42208402817f0b1c2938cf509da006c00484cf195a08b205bc1ef0406149c2d4801b1332307c61e8465001e30240ee405783de0af40644015802a0072014c02916b100560b68015060e02dc02b81f4816f005459c830680af08bc12c855f02660a44094401586020b5412b8015044605b402b80bf03ea178c5ac80430cde06c411385b1058e07bc4cc84bd012202da05fcd2d0601015e0b68015044604cc12c81f5058a06c41808b67026a175c4d14015803a05b40698c5500ae0c0405f8135056a11c40b38091002a06c2069c16d01a604cc0fa80f1051211c45ac855f0cd634242d68c05060e04fc021842b0201034e2488b45060e1c2c02180d313ee07d2069c56916b2157c014c66b0b5a093200fc2e304da26a426b8b8b0a8613dc069806100522144171826d1352135c5c5854309ee07bc10a82cb011e007c06980610052214c244805d0cc602dc0488c9308da204c29783a7003608ac1e0847308c500a606980610052252c13682e31352135c1658b8b016e02444f9402984da0b8c4d484d705962e2c05b809108e2059c069806103de0b8c165826d1352135c047801f01fa2e2c05b809102b224cc24284bd0b9a2cec5db89790006253421c802905e90566069806104da0b8c4d484d703de0854165808f003e0174331889905960b8c13689a909ae2e2c05b8091028711c40b340d384da0b8c4d484d703de0854165808f003e017433180fd171602dc048854309ee034c0a18017133a059c10741439a5a000c0a189f305b9050e0a18251133a059a0a1c485028627cc14f4143976e175c2e784bc81a709b417189a909ae07bc10a82cb011e007c02e866301fa2e2c05b80910a8613dc0ae81790546094c236852f05a2006c36884cf0c0e087c0c68d2d062e06fc08c8142803f034c00f41439676178462280b1034612140ae4057980a015c62a4125839e0afc0c6411d85a2060415281ed033503264f2806f01920562088cc0d0a71020e0348218810307cc0e081f880c31684023ccc3008b0b54041802d805e0b540308b390b42334c04082ab04d2085466e85a1005a033405c402f808a0204022806119e60b545c18571167209a40c7802d038600bc10d404580c22ce42c9804504d20a4429c8197008e063a022c06105aa312c0a180450ace2ce40c781f716b2157c1b6404582220b5413c82eb055603f404080610b2606f410b826f024a01140b9411196720a1c14581d680c31b04088402f8a2e3094187836b07ca0c841ae402d80c232ac01781d90059044608e811105222ce416d819f05d205a40cb419f823a04441488b3919e6065e185825903ed04763608197023a33cc0c7419782222ce416d82e9008e063c0b4c1ef01fa034c2678bad04c608a40f48216808f011c19081f7033e0684160846d12ee19b4456860b0dbd044659c81110abe04a61438366822302042d08c4b167207da087c259062103f616d8cfe81170b2c102808b040102d63968067016501de5ce83d70b3d019e396849105ae01dc19484e105fe019c16380fd04be0a3417540778e5a01dc17f810f167203f203bc72d05fe1cb41c9812d0226315405a82d7092227b46028185058e0bac13c80fd003e0d3c0988169072a0e9c1bd83b900ee19ac336819d0b5a1934184854f0a7a065c2b383350222161207ec2d7058e0bac13c872d072604b415b85bb16b2157c07e81290cd60af42d689ef05d905a61a78131074e16940fe8b2481fb1cb417f82d7058e0bac13c82b3072604b462a80b5180a088411a80f105da353c02783a100ea05a407e81fe83f329040f981c1067e28da0e0c34b038107ce51e8b2306862c4a0e6c99f1791054e5678a1d02a629c20ccc45118e903be16f80ee82af29bc50d814f14c105460fc8151029e055c5354151942e054450541678a5e1bbc6bc413b960e04ec1a38339146d04ee5198341160100462048c33002104e615c813a8247145c0914137882634f2091c5a315b5023e0f8809d011e0df41f140fb80d201bc06780cd07d2050206ec489056207bc0f98459193d01de0668c5480cf315405a82e500ce03ea027c123015e013c24882e518aa0e440b389cf016a0e8403b82eb058e0ee406e83210a6e036c58a8a3f00720cf45844123809e02bc1c88c050246) (ReplayFast.packedGroup 6 0x4ca022c0450c8a040208ac9b5135e00a450c410d8a2e02d2080ca45165603f458f40e7948a2c3c0148b2a81c3130c1bf40b595862ab40738ab8803b007405a81cf0abe04244d280ab1362168c5ac8267016619ac2d6824d0202159c1f685990a7a038205ac0b50165042618a80fb0b46145207dc0b3002a02d600f8192815702d40c640618156043403040b5831e005405a81090546003c0df8283002a094c16c812d03de007c0b782210abe03ec0cd830282270b1c2db4109825a00b400a40fb8a5e05e2033c0b501f6053403380b5034a007c17c40fb823202d407d810901e20a84159801f034d042608c80b501f6112c297829e814b02941c140fb85460464129406384de018a075c0b5002903a61f78ac081af32dc5e040cd8a2e04ca000c001153e15ec56640a7814e286203cc079056d029e55680f71571020e00f801480d3340c00a404f9302013a023c54b1745009e1b98132804303a401080270b42035a013c02101d205940b880270b4e2f8c2e889c908a2154a013c0e90042009c03482911806169c2d08047193901a607486c10041009e01080e90b4205c467580e8804303a40b2817102d6009c010865d019a03ac4e14021804e020c03480e902ca05c40b58acd0042042444e402780da01d4074816502e205ac093807501d205940b88043014e009c1ab8264814f05c409480a6818306240c380c081af12240ad40a782e205940418075010a010a041c0e902ca05c40b5851700ea0d6c1b183690332154c02180270bde035a034c0830a2e029c04180e902e205ac0348199024501a607d8083014e00cc074817102d601a4067831b174e0454260845d079a050408981d3178903ee04183ba814f029c0418516814f029c04181710caa04ca053c08301d205ac05380fa826316d463740fb82e2059407480830262039428b8487026632f431f83311a96130427d813500de03ec0e38bc4826b020c0b88517026618fc5178bc482672ae456680f51559029e01980a6826311442098cbd0aa504a61ab835306b6096a041c0750252010c04180e902e205ac3a7848303021e443c98d790cca14bc237837b074e0c341848a010c4904a6036807501d205940b8816b024f11cc6ae848718de0d4c0cc8416824700cc08ac4731add0396243819905ee0392089c4d702290086243802119e1020e074804902d611d424f82a9032205c4067809b0332020a075c16b02e2059407480cd091606a417085250cb9033624581a9055e197403780cd07f2066407540e982260a3c08e807502e20594036816b0d4e010c07485710ada2e24042836317e20f92042c08514d903a60138c6b17120984074411d82260a440914113802a044c149800f00ea04740948517024d04a60b5817107ca01bc03a89e309820c6a093c1c317890476089800f0526070c00a826113c601d45b58bc4823717fc1f24113802a01d40914111801e07dc5ac8859031d00a61a48028821f0eac014410d885200a2084c427005103f61a1802881ef0cf401440f5867600a2073c3390051039621c8136807700ec07283d2804311cc01083c9167a14241f08ba3000a341a071c233039e005c13f8211031a12140e540e18466073c00b820f090a0e9c1bd89d517420e6204fc09f056d009e013858881bf10fc00140dd82fa052c00140d38052145c0f540b782ea038a046c68b06fe023406840af94ce00a2020c04109d1023e1d7802880fb2b542a68ac2803300c402a8655015e0b2c03d807d0ab2023c00c40af8662130461440ab863e00a2032c0650051021e069821081030dd40408028808b07ac0144015808a22cc00a4061880211241ff4045803a0ad400a813503ea11dc16489d508da19b43058975042500be2188029805201143fa820b005e251c219847301ea02dc12c891b0792043c12489cb0896232404880ed01150116014802f128e0f24105843308e6122407a80b705f625141d1894306f614bc0ce8cd1089500be014878f005223e4014802f0fea03d405b82591192007c48d402f80522514240802f06f6082c07a80b708e205fc2978d79074e06742258665061203b43128473087e2e52017c943005300bc0578029008a03d405b824f010e00bc3be806111cd00a6084802f010e1f9c07a80b70d82159c07e8028810f021c06a85a1005d021e01780df0b4202ac06e81091982021c02140df8b42011c66740dd805e04243e0804501ea02dc12780cb1109011601785a1005e330407b804501be2214162802f0d82169c28182d910da03744e08208808b00bc2448473096a043408480e101ce01141dd40e781ce173459d8485176e02ac06f80d511cd038606f85cd1676249c070895a821b330401740f7805e02be2d080b9015e0eea073c109000503864bc80d50155037e2e9867101ea2d6405b402f821206d407b80af04ba00bc05580df0bae039c5db40df81ea02dc2e78667097a0e5404880df0a4e2ddc070402f81ee00bc070410999aa168400780de81eb0434070810d041603d407b836f01bd03d608680f504160e4c12e81090a5e348433282c101ee038401782d5059a02ac13c8221023a21640da410d8222168408641118f1e33ec464410f8a5e250a086c10d08ea12241dd84b4821b33ec1a888c881fb157c3f340e7890a0432071c1510005034e14281ce81970b1466940c98b42)))) (q (q (ReplayFast.packedGroup 6 0x2760358ba70a4e0814206809d09de038405e804107aa0f6c09c82ad0bf102f6293820502c604bc57282948177019c04dc02d013500fe0278027174e02f4027808100a602ec0278537007e0402027c02d0031002e027800a819b08c400540cb8246002a061cc59001502ee2e8800a8173037c00540b381ca002a008c011001502b60cc800a8157099400540a582b6002a04fc0b90015026e662800a812b3374005408f9aca002a046cc390015022e660800a810f2fa4005408397ea002a03cc487001501d6251800a80e310fc005406f8872002a035c473001501a6245800a80cf1684005405d876e002a02dc4b700150166259800a80af12c40054055895e002a029c4ad00150146254800a8097129c0054019804201d4037801900a22a640258a9c80a3006403a80cd0bfe2e9c0f28a82803331ac005807500de0bec182863f00322f12025c0f5152e313c54f404182ee00840ba403780160edc013804519622d44004815101ba034406180cb140900c628f808c805b1224005402b8a2e007e21e800a802f002c0178acd095e2b6a00ac4330015003e04780be8017002c00a800f029a0354084400b8016003c0a680f1002e0a5c4ec401785b2005a00ec5050027004c5d14017801e053400b81130017002c07d401380aa00aa005c01d002e007c16c802d1672015c69280db005a003c0a680eb002a2ce45fd8013002e00c4045800b173201440684031802a005c07582d9005a2ce402b8031001e05345fd8013003a090420383b9064e0d7c0684031803a34940758013002a06b400b801f01b500b600a80170356005459c800f00ce007c5364013803a02cc0098057002d004e00b82cb002a00340038013008206240f882d904790076041801785fe00540c9802d002e02ac19083950cca2cec00780eb034a2e445db81a6802f005419082ff001e05340758193005a14dc00b8345028e29ba00bc01503260bfc16a83210036005c04d841b08ee03cc05d8052802f22b40c9400f802e007c00783210a6e168c599400f80d2003a00bc00f10b2000a007c003002e2ff405580eb0656005c00a800f003a00b416a81a508e2069c0fb82c30222157c168822104fa199468482a51676178407681ed0e3e09dc5c88437023a045c6a18b52803b01e400bc193003a029418e81250b4603ac19580ab046609fc00b81cf00620b442af8b590442199433582a50bc2177c2d681ed0e3e348c13381b9091a0804153859b0ace1602018c09100b1007e01b8031002a012c65f805b006214040258c0900ba00140068c1d197e06bc01b82d9183e007c00a806b041a03440018321015a006c0ab8239059901ae00a80310a02145c0258c0900ba2dfc60e81af183e007c06c800306420d9455d8a5302a60e5c0d0404b806e005401681b3013d00de00f80370096021c4ec404b806e00c428085110816064a01bc0b3006e00c42808bf7183e25c40c94037853a007e00a801f0a2e00dc016804b051e064c0ca813a8097007c28b8037002a00b40818015003e00c428b8037005a168c5fb809500962bb40f38a30806f025400f80310a0202cc14889a7036d007e00f80150062003c0d78501183a3024068800d000a2164056401f832600c42808015003e32fc1a6812c803f005401881af0a0200dc0f782e3003e30745bf8c0916a600146158119063a03ac119827f04ce047c3668a0c80b3050c1074037802a00c40d7850101d62e6c02e803702f60d941dc403180b204d4075801500e2277401884e70596038c0078b3905b22d8c60a8517179214441948237191a04ac035851308ae051c2ee82ba81c704d403889dd00b2029600a801f016501c602c80a500e2007400a807101ab00b459c809e80e3016406a800f058e04d4075801505b22d8c28b8c3505320d6c038806b0082038c24683cf06b2105c20a8b990bde2b92071c0eb028e089206ac059014a04d404a80eb002a02cc00f80e2814b005416780a480b303ac06a8135012a01640a380150a2e01ac5cc836b03260b64246832909c6046a02cc1350a2e0dac1b1835b06d22dd406a80951946000c190819300b229ec0ec8a7880b303ac00a8345091a105c03383cf00b222b206ac0d5032600540168271013d035600a80d50b4600b409a80eb0a2e06cc1b1836b184a04dc46c83e4826f07342ed40d581aa064a04ac0950029035600a802d01aa027a09ac1351422076450784e71792144450e85490b52286a09ac1e703c229f42738bc90a222a4c2a485a91521047600a8177023a05d208cc48d0b19036e5e289b702a900ce01980da81af058406b40f185120a0c15040cb84d60b4a064c029162102fe065875b01921dfc3c8801505de000c16280bf0f120464239813681931e440648003026a09643a840c981920052065c0f10f12355c02180cb0efe050400180150f220e4c3a882890abe10ac09f40f181961dfc0a0800304f608843c883930ea203c411a40cb802a032c3c841418f220bf400a40db8072036a09bc6c10b42174409b823f14e904fe13986c0825b007c09d410382060072094c12d161a04a4521413b803a0a5208ec0750239016604d81d500b1016e00f805a826f168466640bf817e005209ac3510029006619884c100323282096c12d01fa00a4582412d947603d451a412981ee2c72093ca1501ee2ad2091c0b5095e) (q (ReplayFast.packedGroup 5 0x17401e831b000e00240028099006e00a401883610a2e00e201bc44d06e20874265803718f22d0401f4039816e0074035805d001605140348059003600fa018c06b00ea2f3200ec01101a2017428b83d7003a2e9c0ee401d803a017428b8031004d00be0178002803b004402e801c8027004402e80128067004402e8015006a00c602a8030805301e40358ba88023017400880750066033c03c802909fe012c09440298022012c03a80288023004402e851700a2014c014c033019e017452480c91661004602e8011005200de02a8cd48053033c019805d01a61a1c26584c3011201741b8832d00be352c5b6805d019e00cc0144011808e00dc22f8033019e017401c8055014e101400840398082000c01c80370066033c02e80e7004e0f246528c330a92054a020c0370066033c02e8071004e01bc022832d194a30cc26084cb01de0102022c05d0066033c013863f08221a9c05b817b008a0a52037c3c90066033c013805d065e329442c8041057a1582018c031157d00e601c804780ba145a01cc05d0b5200cc0678039065a029a01cc05d0036016401b845f0066033c04780a6806f118c01b8033019e017428b8114806f118c02a805d0a2e281a019c05d081a2e9c01c8b51098601ac343803700ea0f442318183055a0ae401981ba806f033c02e8c8f006e286456680fd157100de20684c30d0e13045a88ba717460d8403c808b079203340c182ad057200ce101856080170174038800a8063292407b8b10803700c400d8055006e00cc2d48517066602d201bc01b00aa003c66b4031806e003c018801b00aa29a4023850d0219011e0938a1515520f6452d814f017100de28b80310036015401980b4806300c42d4832c8063005400dc0ab00aa012c293851700de00dc1dd85a90016006c018832d0792033201bc06f00aa00dc0238037030a01bc02a804b1962191406e80b7001200141dd85a90e5a00c460b80cd07922e940a440478a2e009c2d48255065a2e8c09e8662806f0eec001806f0a2e015402585270b5200c401b801b019a0cb4207804680df015428b850d0b520cc4099402994322b340148aac806700cc3224019812a01e4037801900d6020c1e485b50cfe030c06b807a812b01e403780190262020a040c0bf074e1e4a031c3c901850116027816303c62f12020c04f001601040bd81050216011419780350ac2025414a40458116019c14a403f82022b342a48b2101fa291a005c04f004e002c06e817b007a0f7426081db00c60712005c04f004e2e9c040803f00d6026c02580bb013a011408084f9063200e461e85a9176614cc06885970a420a9c10b800b03bd) (ReplayFast.packedGroup 4 0xdec1924009805a2baa003c005001100060b08019004e01c400e8073001e006c0108519000200a44c880070aa900a6013801d00e20084039800f003614640bb800107ba0064021857100520d5c0424029803a01c41bb401b86d231b40568a690a7e006c021400f804e003a00ec027077601c405985170039009e038804e804b001c612401d8caa02ba00bc4d31901001e5fe807100d6001c00b810b004e01ac038802d00b2015c3b2801d02ea1dbc01482e303de345403b8216803b00841b48a9e802f01c4035802d00ae009c13c8b47020e01b40608c6f002e1d941fb8025003900a605180a10099009e0388009077601ac0388086803b0a043c3400f801e02041d18067003e016a00dc0e91569005e03580ff1335004e0908c54800b005c0098005003e145c02a80711586043c0328742802f001400f851700e201fc50c4013813e001400f83ba800b007c002809f0056006c002807c8023145c56a400b800a0eea004c0050155001e043800580220174002800718d600d400c8015005e2b32003c00700ba00142ff800b002e000a003c05d000e011c065400780ba3352002c05d0a2e00440688009000a001c013400980220174009803513e2132c2268028800f00cc002c01d00ba001426084e509d6004c01f805515b5001600e801101a2))) (q (ReplayFast.packedGroup 3 0x60400080030f2600540218481017e11b41bd80810bea1784312800511661dec38f80c70f0e159c1f9800f0011001600380bf08da1d640c0848106f618941e0874f033a0d5418480ed000a030a000c02d000e1e4c00a8043090202fc236852f06f6020403880490e9e05fc6bc819d0cca0c24312806b07820064061810b01f2000400b8261195e26ec008846306fe00345c480250b55005600380bf0f260dec04080210e9e06741aa830901da0052010c007017e11b429787930042031404886d10c1619b45b988b30ef500860038764803b01ac125401b800a00ea00ac01500c5006603583de80030004609400f8a7a) (q (ReplayFast.packedGroup 2 0x14006874f02fe06740a186250eca024c1e083c3078a00b4003806b0272061423180030086120405f837b18aa301400980b10b7e113408b856712ae0e6c28d8b9f00c2150419180230152007c577801b0039003600380970ec9002600380bf08da14bc30386650da21d946bc8091018a1d3a002c0070eb2) (ReplayFast.packedGroup 1 0x4016806700d60294005808c8003001c05f80810f260dec297846d002a010c2408001000610ac00485f50c36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19333 : (runProg 6 (evenMask 217) (s19333,get4 s19333 0) p19333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h24 h56 h60 h62 h64 h80 h84 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1214 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1220 20) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s19333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5021 u102 102) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),(R Z6654 u52 52),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2214,Z3652⟩,⟨⟨(R Z193 u84 84),(R Z5230 u23 23),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z7404 u16 16) u80 80),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u45 Z2393 45),(R (R Z4007 u8 8) u32 32)⟩,⟨⟨Z496,(R (R Z5537 u23 23) u32 32),Z496,Z496⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7735 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2605 113),Z4451⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6058,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1934,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z4830 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5090 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2242,Z3721⟩,⟨⟨Z284,(R Z5269 u103 103),Z284,Z284⟩,⟨(R u29 Z1475 29),(R (R Z7441 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2461 u16 16) u64 64),(R Z4091 u103 103)⟩,⟨⟨Z536,(R Z5602 u32 32),Z536,Z536⟩,⟨Z1782,(R Z7783 u52 52),Z1782,Z1782⟩,(R u113 Z2714 113),(R (R Z4591 u102 102) u103 103)⟩,⟨⟨(R Z748 u16 16),(R (R Z6234 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2003,(R u127 Z3300 127),(R (R Z4871 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5119 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1347,(R Z6863 u52 52),Z1347,Z1347⟩,(R u106 Z2283 106),Z3765⟩,⟨⟨Z343,(R (R Z5443 u22 22) u32 32),Z343,Z343⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7461 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2506 113),Z4152⟩,⟨⟨Z558,Z5693,Z558,Z558⟩,Z1825,(R u56 Z2793 56),(R (R Z4742 u8 8) u102 102)⟩,⟨⟨Z929,(R (R (R Z6346 u16 16) u64 64) u80 80),Z929,Z929⟩,Z2083,Z3384,Z4927⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5160 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R (R Z7197 u16 16) u80 80),Z1390,Z1390⟩,(R u109 Z2326 109),Z3866⟩,⟨⟨(R u65 Z434 65),(R Z5494 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1593 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2549 113),Z4231⟩,⟨⟨Z593,(R (R Z5790 u102 102) u103 103),Z593,Z593⟩,Z1858,(R u106 Z2982 106),(R (R (R Z4799 u8 8) u22 22) u23 23)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z6430,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,(R u106 Z2184 106),Z3572,(R Z4973 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),(R (R Z6749 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2223,Z3672⟩,⟨⟨(R u65 Z227 65),(R Z5239 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u60 Z1429 60),(R (R Z7409 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u127 (R u109 Z2411 109) 127),(R Z4031 u8 8)⟩,⟨⟨(R u106 Z500 106),(R (R Z5553 u23 23) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1712,Z7743,Z1712,Z1712⟩,(R u113 Z2615 113),(R (R Z4519 u32 32) u102 102)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6078 u52 52),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1943,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z4840 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5097 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),(R Z6812 u52 52),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2251,Z3737⟩,⟨⟨(R Z295 u102 102),(R Z5280 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1485 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2472,Z4103⟩,⟨⟨Z543,Z5612,Z543,Z543⟩,⟨Z1789,(R Z7816 u64 64),Z1789,Z1789⟩,(R u56 Z2737 56),(R Z4602 u102 102)⟩,⟨⟨(R Z773 u80 80),(R (R Z6294 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2035,Z3325,Z4904⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5130 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1353,(R (R Z6873 u52 52) u64 64),Z1353,Z1353⟩,(R u45 Z2302 45),Z3826⟩,⟨⟨Z380,(R (R Z5454 u22 22) u32 32),Z380,Z380⟩,⟨(R u93 Z1529 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2510 113),(R Z4160 u103 103)⟩,⟨⟨Z562,(R Z5712 u32 32),Z562,Z562⟩,Z1833,(R u56 (R u24 Z2844 24) 56),(R Z4751 u8 8)⟩,⟨⟨(R Z933 u84 84),Z6374,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u109 (R u106 Z2110 106) 109),Z3422,Z4932⟩⟩,⟨⟨⟨Z172,(R Z5209 u22 22),Z172,Z172⟩,⟨Z1395,(R (R Z7299 u16 16) u80 80),Z1395,Z1395⟩,(R u62 (R u45 Z2332 45) 62),Z3875⟩,⟨⟨(R u65 Z447 65),(R (R Z5512 u23 23) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1645,(R Z7500 u64 64),Z1645,Z1645⟩,(R u113 Z2553 113),(R (R Z4325 u22 22) u32 32)⟩,⟨⟨Z601,Z5974,Z601,Z601⟩,Z1863,(R u60 Z3009 60),(R (R Z4807 u8 8) u22 22)⟩,⟨⟨(R u20 Z1003 20),Z6518,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u106 Z2188 106),Z3589,(R Z4982 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5061,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1192,(R (R Z6780 u16 16) u80 80),Z1192,Z1192⟩,Z2230,Z3682⟩,⟨⟨Z247,(R Z5249 u102 102),Z247,Z247⟩,⟨Z1445,(R (R Z7418 u16 16) u80 80),Z1445,Z1445⟩,(R u127 (R u109 Z2424 109) 127),Z4055⟩,⟨⟨(R u106 Z504 106),(R Z5572 u23 23),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1737 u42 42),(R (R Z7758 u52 52) u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4535 u32 32)⟩,⟨⟨(R Z719 u80 80),Z6126,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1983,(R u62 (R Z3183 u61 61) 62),(R (R (R Z4850 u8 8) u32 32) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5105 u23 23),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1323,(R Z6838 u64 64),Z1323,Z1323⟩,(R u60 Z2262 60),Z3756⟩,⟨⟨Z300,(R (R (R Z5422 u22 22) u23 23) u102 102),Z300,Z300⟩,⟨(R u93 Z1490 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2483 u80 80),(R Z4132 u22 22)⟩,⟨⟨Z547,(R Z5653 u32 32),Z547,Z547⟩,⟨(R Z1814 u103 103),(R (R Z7822 u52 52) u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u62 Z2751 62),(R Z4628 u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6314 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u56 Z2044 56),Z3337,Z4909⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5139 u32 32) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1357,(R (R (R Z7076 u16 16) u52 52) u80 80),Z1357,Z1357⟩,(R u109 Z2314 109),Z3831⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5459 u22 22) u32 32),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1565 29),(R (R Z7472 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2514 113),Z4172⟩,⟨⟨Z569,(R (R Z5726 u32 32) u103 103),Z569,Z569⟩,Z1847,(R u49 Z2895 49),(R (R Z4759 u8 8) u102 102)⟩,⟨⟨(R Z984 u84 84),Z6390,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u106 Z2164 106),Z3456,(R (R Z4955 u22 22) u32 32)⟩⟩,⟨⟨⟨Z180,(R (R Z5214 u22 22) u103 103),Z180,Z180⟩,⟨Z1407,(R (R Z7303 u16 16) u80 80),Z1407,Z1407⟩,(R u62 (R u45 Z2339 45) 62),Z3879⟩,⟨⟨Z471,(R (R Z5521 u23 23) u32 32),Z471,Z471⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7556 u52 52) u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2557 113),(R (R Z4339 u22 22) u103 103)⟩,⟨⟨Z611,(R Z6006 u52 52),Z611,Z611⟩,Z1867,(R u127 Z3043 127),(R (R Z4816 u8 8) u23 23)⟩,⟨⟨(R u93 Z1076 93),Z6550,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2199,Z3633,(R Z4993 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5065 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z6787 u16 16) u52 52) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2238,Z3706⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z5259 u32 32) u102 102),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z7435 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R Z2457 u16 16),(R Z4079 u32 32)⟩,⟨⟨Z518,Z5593,Z518,Z518⟩,⟨(R u106 Z1758 106),Z7777,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4567⟩,⟨⟨Z724,Z6154,Z724,Z724⟩,Z1998,(R u127 (R Z3259 u125 125) 127),(R (R Z4860 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5115,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1336,Z6851,Z1336,Z1336⟩,Z2275,Z3761⟩,⟨⟨Z331,(R (R Z5432 u22 22) u32 32),Z331,Z331⟩,⟨(R u93 Z1496 93),(R (R (R Z7455 u16 16) u52 52) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2487 u80 80),Z4143⟩,⟨⟨Z554,Z5667,Z554,Z554⟩,Z1819,(R (R Z2785 u102 102) u126 126),(R Z4734 u8 8)⟩,⟨⟨Z883,(R (R Z6329 u16 16) u80 80),Z883,Z883⟩,(R (R (R Z2077 u102 102) u103 103) u120 120),Z3353,Z4916⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5148 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,(R (R Z7191 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2319 109),Z3859⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5475 u22 22) u102 102),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7477 u16 16) u52 52) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2521 113),(R Z4219 u102 102)⟩,⟨⟨Z581,(R Z5756 u102 102),Z581,Z581⟩,Z1852,(R Z2942 u125 125),(R (R Z4773 u8 8) u32 32)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z6414,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,(R u106 Z2177 106),Z3463,(R Z4966 u23 23)⟩⟩,⟨⟨⟨Z189,(R (R Z5224 u23 23) u32 32),Z189,Z189⟩,⟨Z1413,Z7315,Z1413,Z1413⟩,Z2382,(R Z3980 u8 8)⟩,⟨⟨(R u106 Z489 106),(R (R Z5532 u23 23) u32 32),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7712 u52 52),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2591 49),(R (R Z4388 u23 23) u102 102)⟩,⟨⟨Z615,Z6038,Z615,Z615⟩,Z1871,(R u60 Z3056 60),(R Z4826 u8 8)⟩,⟨⟨Z1091,Z6586,Z1091,Z1091⟩,Z2210,Z3642,(R (R Z5004 u32 32) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5023 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1143 u88 88),(R Z6658 u52 52),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2215,Z3654⟩,⟨⟨(R u1 Z195 1),(R Z5236 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u60 Z1423 60),(R (R (R Z7405 u16 16) u52 52) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2395 45),(R (R Z4015 u8 8) u102 102)⟩,⟨⟨Z497,(R Z5545 u23 23),Z497,Z497⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113),(R Z4479 u102 102)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6062,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1936,(R (R u60 Z3075 60) u64 64),(R Z4832 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5091 u22 22) u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),(R Z6800 u52 52),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u60 Z2248 60),Z3724⟩,⟨⟨Z285,Z5272,Z285,Z285⟩,⟨(R u29 Z1478 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,Z2466,(R Z4092 u103 103)⟩,⟨⟨Z539,(R Z5603 u32 32),Z539,Z539⟩,⟨Z1783,(R Z7797 u52 52),Z1783,Z1783⟩,(R u113 Z2719 113),(R (R Z4592 u102 102) u103 103)⟩,⟨⟨Z750,Z6238,Z750,Z750⟩,Z2030,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z4877 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5121,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1348,(R Z6868 u64 64),Z1348,Z1348⟩,Z2286,Z3771⟩,⟨⟨(R Z348 u103 103),(R Z5444 u22 22),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z7462 u16 16) u52 52) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2507 113),(R Z4155 u102 102)⟩,⟨⟨Z559,(R (R Z5708 u32 32) u102 102),Z559,Z559⟩,Z1827,(R u127 Z2828 127),(R (R Z4743 u8 8) u103 103)⟩,⟨⟨(R Z930 u84 84),Z6350,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u45 Z2095 45),Z3385,(R Z4928 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z5166 u103 103),Z141,Z141⟩,⟨Z1391,(R (R Z7200 u16 16) u80 80),Z1391,Z1391⟩,(R (R u109 Z2328 109) u125 125),Z3868⟩,⟨⟨(R u65 Z440 65),(R Z5509 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7486 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2550 113),Z4235⟩,⟨⟨Z594,(R (R Z5791 u102 102) u103 103),Z594,Z594⟩,Z1860,(R u106 Z2992 106),(R (R Z4800 u8 8) u22 22)⟩,⟨⟨(R u20 Z997 20),Z6442,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u106 Z2185 106),Z3575,(R Z4974 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5058 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,(R (R Z6764 u16 16) u80 80),Z1186,Z1186⟩,Z2224,Z3675⟩,⟨⟨(R u65 Z232 65),Z5241,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z7415 u16 16) u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u109 Z2412 109),(R Z4032 u8 8)⟩,⟨⟨(R u106 Z501 106),(R (R Z5554 u23 23) u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1734 u42 42),(R Z7748 u52 52),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2616 113),(R (R Z4520 u32 32) u102 102)⟩,⟨⟨(R Z694 u16 16),Z6082,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1945,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4843 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5102 u23 23),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z6815,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2252 60),Z3738⟩,⟨⟨(R Z297 u102 102),(R Z5286 u103 103),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1486 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2473,Z4123⟩,⟨⟨Z544,(R (R Z5617 u102 102) u103 103),Z544,Z544⟩,⟨Z1800,(R Z7818 u52 52),Z1800,Z1800⟩,(R u62 Z2742 62),(R Z4603 u102 102)⟩,⟨⟨(R Z774 u80 80),(R (R Z6298 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u56 Z2036 56),Z3328,(R Z4906 u22 22)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5132,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1354,(R (R (R Z6940 u16 16) u52 52) u80 80),Z1354,Z1354⟩,(R u45 Z2303 45),Z3827⟩,⟨⟨Z383,(R (R (R Z5455 u22 22) u32 32) u102 102),Z383,Z383⟩,⟨(R u93 Z1531 93),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2511 113),Z4167⟩,⟨⟨Z563,(R (R (R Z5717 u32 32) u102 102) u103 103),Z563,Z563⟩,Z1836,(R u56 (R u24 Z2850 24) 56),(R (R Z4753 u8 8) u22 22)⟩,⟨⟨Z936,(R Z6378 u52 52),Z936,Z936⟩,(R u109 (R u106 Z2115 106) 109),Z3434,(R (R Z4952 u22 22) u23 23)⟩⟩,⟨⟨⟨Z174,(R (R Z5211 u22 22) u32 32),Z174,Z174⟩,⟨Z1396,(R (R Z7300 u16 16) u80 80),Z1396,Z1396⟩,(R u45 Z2333 45),Z3876⟩,⟨⟨Z455,(R (R Z5513 u23 23) u103 103),Z455,Z455⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7516 u52 52),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2554 113),(R (R Z4327 u22 22) u32 32)⟩,⟨⟨Z605,Z5978,Z605,Z605⟩,Z1864,(R Z3025 u63 63),(R (R Z4808 u8 8) u22 22)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z6534,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,Z2189,Z3613,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5062 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z6782 u16 16) u80 80),Z1193,Z1193⟩,Z2235,Z3683⟩,⟨⟨Z256,(R Z5250 u103 103),Z256,Z256⟩,⟨Z1451,(R (R Z7419 u16 16) u80 80),Z1451,Z1451⟩,Z2435,(R Z4063 u22 22)⟩,⟨⟨(R u106 Z505 106),(R Z5587 u32 32),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1752 106),(R Z7770 u52 52),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z2677 u84 84) u120 120),(R Z4556 u102 102)⟩,⟨⟨(R Z720 u80 80),Z6130,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1984,(R u127 Z3242 127),(R (R (R Z4851 u8 8) u32 32) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5106 u23 23) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1329,(R Z6842 u52 52),Z1329,Z1329⟩,(R u106 Z2269 106),Z3758⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z5423 u22 22) u23 23) u103 103),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u93 Z1491 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2484 u80 80),(R Z4135 u23 23)⟩,⟨⟨Z548,(R (R Z5654 u32 32) u102 102),Z548,Z548⟩,⟨Z1815,(R (R Z7836 u52 52) u64 64),Z1815,Z1815⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4631 u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6318 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u56 Z2047 56),Z3339,(R Z4910 u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5140 u32 32) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1358,(R (R Z7077 u16 16) u80 80),Z1358,Z1358⟩,(R u109 Z2315 109),Z3854⟩,⟨⟨(R Z401 u80 80),(R (R Z5464 u22 22) u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2515 113),(R Z4195 u22 22)⟩,⟨⟨Z574,(R (R Z5727 u32 32) u103 103),Z574,Z574⟩,Z1848,(R u49 Z2901 49),(R Z4762 u8 8)⟩,⟨⟨(R Z985 u84 84),Z6394,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u106 Z2166 106),Z3458,(R (R Z4957 u22 22) u102 102)⟩⟩,⟨⟨⟨Z182,(R Z5216 u22 22),Z182,Z182⟩,⟨Z1408,(R (R Z7305 u16 16) u80 80),Z1408,Z1408⟩,(R u109 (R u106 Z2356 106) 109),Z3881⟩,⟨⟨(R Z483 u42 42),(R Z5522 u23 23),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7582 u52 52),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2558 113),(R Z4351 u22 22)⟩,⟨⟨(R Z612 u80 80),Z6010,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1868,(R u127 Z3044 127),(R (R (R Z4818 u8 8) u23 23) u103 103)⟩,⟨⟨(R u93 Z1077 93),Z6554,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2203,Z3635,Z4997⟩⟩⟩,⟨⟨⟨⟨Z35,Z5067,Z35,Z35⟩,⟨(R Z1198 u88 88),(R (R Z6788 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2239,Z3716⟩,⟨⟨Z275,(R (R Z5260 u32 32) u103 103),Z275,Z275⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z7436 u16 16) u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R (R Z2458 u16 16) u64 64),Z4083⟩,⟨⟨Z519,(R Z5598 u32 32),Z519,Z519⟩,⟨(R Z1761 u102 102),Z7780,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2681,Z4568⟩,⟨⟨(R Z745 u16 16),Z6182,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1999,(R u127 (R Z3260 u125 125) 127),(R Z4863 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5116 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R Z6855 u64 64),Z1341,Z1341⟩,Z2277,Z3762⟩,⟨⟨Z332,(R (R Z5434 u22 22) u102 102),Z332,Z332⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7456 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2490 49),Z4144⟩,⟨⟨Z555,(R (R Z5672 u102 102) u103 103),Z555,Z555⟩,Z1820,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z4736 u8 8) u22 22)⟩,⟨⟨(R Z908 u22 22),(R (R Z6330 u16 16) u80 80),(R Z908 u22 22),(R Z908 u22 22)⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3359,(R Z4922 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,(R (R Z7194 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2321 109),Z3860⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5476 u22 22) u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2528 49),(R Z4220 u102 102)⟩,⟨⟨Z585,(R Z5762 u103 103),Z585,Z585⟩,Z1854,Z2946,(R (R Z4775 u8 8) u102 102)⟩,⟨⟨(R u20 Z991 20),Z6418,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u106 Z2180 106),Z3467,(R (R Z4968 u23 23) u32 32)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5225 u23 23),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1416,Z7327,Z1416,Z1416⟩,(R u45 Z2383 45),(R Z3983 u8 8)⟩,⟨⟨Z491,(R (R (R Z5533 u23 23) u32 32) u102 102),Z491,Z491⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7720 u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2602 113),(R (R Z4392 u23 23) u103 103)⟩,⟨⟨(R Z616 u80 80),(R (R Z6042 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u45 Z1873 45),(R u60 Z3062 60),(R (R Z4827 u8 8) u32 32)⟩,⟨⟨Z1127,(R Z6606 u52 52),Z1127,Z1127⟩,Z2211,Z3644,(R Z5006 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5024 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),(R Z6666 u52 52),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2217,Z3656⟩,⟨⟨(R u1 Z201 1),Z5237,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1427 20),(R (R Z7406 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 Z2397 45),(R (R Z4019 u8 8) u103 103)⟩,⟨⟨(R u106 Z498 106),(R Z5546 u23 23),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7740 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113),Z4495⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6066,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1937,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z4833 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5093 u22 22) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z6803,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2249,Z3733⟩,⟨⟨Z287,(R (R Z5277 u102 102) u103 103),Z287,Z287⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2467,Z4099⟩,⟨⟨Z541,(R Z5608 u102 102),Z541,Z541⟩,⟨Z1787,(R Z7803 u52 52),Z1787,Z1787⟩,(R u113 Z2720 113),(R Z4599 u102 102)⟩,⟨⟨(R Z771 u80 80),Z6242,(R Z771 u80 80),(R Z771 u80 80)⟩,Z2032,Z3319,(R (R Z4878 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5122,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1349,(R Z6869 u52 52),Z1349,Z1349⟩,(R u45 Z2297 45),Z3773⟩,⟨⟨(R Z349 u103 103),(R (R Z5445 u22 22) u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1527 93),(R (R Z7463 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2508 113),(R Z4156 u102 102)⟩,⟨⟨Z560,(R (R Z5709 u32 32) u103 103),Z560,Z560⟩,Z1829,(R u127 Z2831 127),(R Z4745 u8 8)⟩,⟨⟨(R Z931 u84 84),Z6358,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u45 Z2096 45),Z3417,(R Z4929 u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5167 u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1393,(R (R Z7296 u16 16) u80 80),Z1393,Z1393⟩,Z2329,Z3873⟩,⟨⟨(R u65 Z441 65),(R (R Z5510 u23 23) u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7495 u52 52),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2551 113),(R (R Z4314 u22 22) u23 23)⟩,⟨⟨Z599,Z5954,Z599,Z599⟩,Z1861,(R (R Z2994 u124 124) u126 126),(R (R (R Z4802 u8 8) u22 22) u32 32)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z6494,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,(R u106 Z2186 106),Z3578,(R Z4980 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5059 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z6768,Z1187,Z1187⟩,Z2225,Z3677⟩,⟨⟨(R u65 Z233 65),Z5242,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1440,(R (R Z7416 u16 16) u80 80),Z1440,Z1440⟩,(R u127 (R u109 Z2420 109) 127),Z4051⟩,⟨⟨Z502,(R (R Z5560 u23 23) u103 103),Z502,Z502⟩,⟨Z1735,(R Z7753 u64 64),Z1735,Z1735⟩,(R u113 Z2617 113),(R (R Z4523 u32 32) u103 103)⟩,⟨⟨(R Z695 u16 16),Z6086,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1946,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z4844 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5103 u23 23),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R Z6817 u64 64),Z1304,Z1304⟩,(R u60 Z2259 60),Z3739⟩,⟨⟨(R Z298 u102 102),Z5298,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1487 93),(R (R (R Z7447 u16 16) u52 52) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2475,Z4124⟩,⟨⟨Z545,(R Z5619 u102 102),Z545,Z545⟩,⟨(R Z1812 u103 103),(R Z7820 u52 52),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2746 56),(R Z4604 u102 102)⟩,⟨⟨Z776,(R (R Z6306 u16 16) u80 80),Z776,Z776⟩,(R u56 Z2038 56),Z3333,(R Z4907 u23 23)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5133,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R (R Z6944 u16 16) u80 80),Z1355,Z1355⟩,(R (R u45 Z2312 45) u61 61),Z3829⟩,⟨⟨Z386,(R (R (R Z5456 u22 22) u32 32) u103 103),Z386,Z386⟩,⟨(R u93 Z1532 93),(R (R (R Z7468 u16 16) u52 52) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2512 113),Z4168⟩,⟨⟨Z565,(R (R Z5719 u32 32) u102 102),Z565,Z565⟩,(R Z1839 u52 52),(R u56 (R u24 Z2856 24) 56),(R Z4755 u8 8)⟩,⟨⟨Z979,Z6382,Z979,Z979⟩,(R u109 (R u106 Z2116 106) 109),Z3451,(R Z4953 u22 22)⟩⟩,⟨⟨⟨Z176,(R Z5212 u22 22),Z176,Z176⟩,⟨Z1400,(R (R (R Z7301 u16 16) u52 52) u80 80),Z1400,Z1400⟩,(R u62 (R u45 Z2337 45) 62),Z3877⟩,⟨⟨Z459,(R Z5515 u23 23),Z459,Z459⟩,⟨(R Z1654 u88 88),(R Z7521 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2555 113),(R (R Z4334 u22 22) u102 102)⟩,⟨⟨Z606,Z5990,Z606,Z606⟩,Z1865,(R u127 Z3038 127),(R (R Z4813 u8 8) u23 23)⟩,⟨⟨Z1042,Z6538,Z1042,Z1042⟩,Z2197,Z3620,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5063,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),(R (R Z6785 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2236,Z3684⟩,⟨⟨Z265,Z5253,Z265,Z265⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z7421 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,Z2446,Z4071⟩,⟨⟨Z506,(R Z5589 u102 102),Z506,Z506⟩,⟨(R u106 Z1753 106),Z7771,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2678 u84 84) u124 124),(R Z4559 u103 103)⟩,⟨⟨(R Z721 u80 80),Z6138,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1987,(R u127 Z3245 127),(R (R Z4853 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5109 u23 23),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1330,(R Z6847 u64 64),Z1330,Z1330⟩,(R u106 Z2270 106),Z3759⟩,⟨⟨Z328,(R (R Z5425 u22 22) u23 23),Z328,Z328⟩,⟨(R u93 Z1493 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2485 u80 80),(R Z4136 u23 23)⟩,⟨⟨Z550,(R Z5657 u32 32),Z550,Z550⟩,⟨(R Z1817 u103 103),(R Z7840 u52 52),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2783 u102 102) u120 120),(R Z4632 u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6322 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2052 u8 8),Z3351,(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5142 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1359,(R (R Z7080 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2317 109),Z3855⟩,⟨⟨(R Z402 u88 88),(R Z5468 u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1581 93),(R (R (R Z7474 u16 16) u52 52) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2516 113),Z4203⟩,⟨⟨Z579,(R Z5738 u32 32),Z579,Z579⟩,Z1850,(R u113 Z2921 113),(R Z4763 u8 8)⟩,⟨⟨(R Z986 u84 84),Z6406,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u106 Z2171 106),Z3460,(R Z4960 u22 22)⟩⟩,⟨⟨⟨Z185,(R Z5217 u22 22),Z185,Z185⟩,⟨Z1409,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1409,Z1409⟩,(R u109 Z2359 109),Z3902⟩,⟨⟨Z486,(R (R Z5523 u23 23) u102 102),Z486,Z486⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z7606 u52 52),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2587 49),(R (R Z4377 u23 23) u32 32)⟩,⟨⟨(R Z613 u80 80),Z6014,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1869,(R Z3049 u124 124),(R (R Z4820 u8 8) u23 23)⟩,⟨⟨(R u93 Z1082 93),Z6570,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2204,Z3637,(R Z5002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5068,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u88 88),(R (R Z6789 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2240,Z3718⟩,⟨⟨Z276,(R Z5262 u32 32),Z276,Z276⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z7437 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R (R Z2459 u16 16) u64 64),(R Z4087 u102 102)⟩,⟨⟨Z522,(R (R Z5599 u32 32) u102 102),Z522,Z522⟩,⟨Z1765,(R Z7781 u64 64),Z1765,Z1765⟩,(R u113 Z2708 113),Z4571⟩,⟨⟨(R Z746 u16 16),Z6202,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2000,(R u127 (R Z3261 u125 125) 127),(R (R (R Z4868 u8 8) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5117,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,(R Z6857 u52 52),Z1344,Z1344⟩,(R u106 Z2279 106),Z3763⟩,⟨⟨Z334,(R Z5437 u22 22),Z334,Z334⟩,⟨Z1500,(R (R Z7459 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2498 49),(R Z4147 u32 32)⟩,⟨⟨Z556,(R Z5674 u102 102),Z556,Z556⟩,Z1822,Z2787,(R Z4738 u8 8)⟩,⟨⟨Z926,(R (R Z6334 u16 16) u80 80),Z926,Z926⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3373,Z4924⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5157 u102 102) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,(R (R Z7195 u16 16) u80 80),Z1388,Z1388⟩,(R u109 Z2322 109),Z3861⟩,⟨⟨(R u1 Z408 1),(R (R Z5482 u22 22) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1591 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2530 49),(R Z4223 u103 103)⟩,⟨⟨(R Z588 u16 16),(R Z5763 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1856,(R u62 (R u60 Z2947 60) 62),(R Z4778 u8 8)⟩,⟨⟨(R u20 Z992 20),Z6422,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u106 Z2182 106),Z3496,(R (R Z4970 u23 23) u102 102)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5226 u23 23) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u60 Z1417 60),(R (R Z7398 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2384 45),(R (R Z3991 u8 8) u22 22)⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5534 u23 23) u32 32) u103 103),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7721 u52 52),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2603 113),(R Z4403 u23 23)⟩,⟨⟨(R Z617 u80 80),Z6046,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u109 Z1917 109),(R u60 Z3068 60),(R Z4828 u8 8)⟩,⟨⟨Z1128,Z6610,Z1128,Z1128⟩,Z2212,Z3645,(R Z5007 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5030 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1145 u88 88),(R (R Z6670 u52 52) u64 64),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2220,Z3671⟩,⟨⟨(R u65 Z221 65),(R Z5238 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z7407 u16 16) u80 80),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u109 Z2409 109),(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z499,(R (R (R Z5551 u23 23) u102 102) u103 103),Z499,Z499⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7742 u52 52),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113),(R Z4515 u32 32)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6070,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1940,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z4838 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5096 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),(R Z6805 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u60 Z2250 60),Z3735⟩,⟨⟨Z290,(R Z5279 u102 102),Z290,Z290⟩,⟨(R u93 Z1484 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2469,Z4100⟩,⟨⟨Z542,(R Z5609 u103 103),Z542,Z542⟩,⟨Z1788,(R Z7811 u64 64),Z1788,Z1788⟩,Z2734,(R Z4600 u102 102)⟩,⟨⟨(R Z772 u80 80),(R Z6270 u52 52),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u56 Z2033 56),Z3320,(R Z4889 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5129 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1352,(R Z6870 u52 52),Z1352,Z1352⟩,(R u45 Z2298 45),Z3823⟩,⟨⟨(R Z352 u103 103),(R Z5449 u22 22),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1528 93),(R (R Z7464 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2509 113),(R Z4159 u103 103)⟩,⟨⟨Z561,(R Z5711 u32 32),Z561,Z561⟩,Z1831,(R (R Z2836 u103 103) u120 120),(R Z4746 u8 8)⟩,⟨⟨(R Z932 u84 84),Z6366,(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z2107 u42 42),Z3420,Z4931⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5208 u22 22) u23 23),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1394,(R (R Z7298 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2331 45),Z3874⟩,⟨⟨(R u65 Z446 65),(R Z5511 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1639,Z7498,Z1639,Z1639⟩,(R u113 Z2552 113),(R (R Z4316 u22 22) u23 23)⟩,⟨⟨Z600,(R (R Z5970 u16 16) u80 80),Z600,Z600⟩,Z1862,Z2999,(R (R (R Z4804 u8 8) u22 22) u102 102)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z6510 u52 52),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,(R u106 Z2187 106),Z3579,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5060,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,(R (R Z6779 u16 16) u80 80),Z1190,Z1190⟩,Z2229,Z3680⟩,⟨⟨Z244,(R Z5247 u32 32),Z244,Z244⟩,⟨Z1442,(R (R (R Z7417 u16 16) u52 52) u80 80),Z1442,Z1442⟩,(R u109 Z2421 109),Z4052⟩,⟨⟨(R u106 Z503 106),(R (R Z5561 u23 23) u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1736 u42 42),(R Z7754 u52 52),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R Z2675 u120 120) u124 124),(R Z4531 u32 32)⟩,⟨⟨(R Z718 u80 80),Z6118,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1948,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z4849 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5104 u23 23) u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,(R Z6833 u52 52),Z1307,Z1307⟩,(R u60 Z2261 60),Z3741⟩,⟨⟨(R Z299 u102 102),(R (R Z5418 u22 22) u23 23),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1489 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2478,(R Z4131 u22 22)⟩,⟨⟨Z546,(R Z5626 u103 103),Z546,Z546⟩,⟨(R Z1813 u103 103),(R Z7821 u52 52),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u62 (R u56 Z2748 56) 62),(R Z4627 u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u56 Z2042 56),Z3335,Z4908⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5138 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,(R (R Z7074 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2313 109),Z3830⟩,⟨⟨Z392,(R (R Z5458 u22 22) u32 32),Z392,Z392⟩,⟨(R u93 Z1534 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2513 113),Z4171⟩,⟨⟨Z567,(R (R Z5720 u32 32) u102 102),Z567,Z567⟩,(R Z1843 u52 52),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R Z4757 u8 8) u32 32)⟩,⟨⟨(R Z983 u84 84),Z6386,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u109 Z2122 109),Z3452,(R Z4954 u22 22)⟩⟩,⟨⟨⟨Z178,(R (R Z5213 u22 22) u102 102),Z178,Z178⟩,⟨Z1406,(R (R Z7302 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2338 45),Z3878⟩,⟨⟨Z460,(R Z5516 u23 23),Z460,Z460⟩,⟨(R Z1655 u80 80),Z7547,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2556 113),(R (R Z4336 u22 22) u102 102)⟩,⟨⟨Z607,Z5998,Z607,Z607⟩,Z1866,(R u127 Z3042 127),(R (R (R Z4815 u8 8) u23 23) u32 32)⟩,⟨⟨(R u93 Z1070 93),(R Z6546 u52 52),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2198,Z3632,(R Z4991 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5064 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u88 88),(R (R Z6786 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2237,Z3691⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z5258 u32 32),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1462 u124 124),(R (R Z7434 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R Z2456 u64 64),Z4075⟩,⟨⟨Z512,Z5592,Z512,Z512⟩,⟨Z1754,(R Z7776 u52 52),Z1754,Z1754⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4560 u103 103)⟩,⟨⟨Z722,(R Z6146 u52 52),Z722,Z722⟩,Z1996,(R u127 (R Z3258 u125 125) 127),(R (R Z4854 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5110 u23 23),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1335,(R Z6850 u52 52),Z1335,Z1335⟩,(R u106 Z2272 106),Z3760⟩,⟨⟨Z329,(R (R Z5426 u22 22) u23 23),Z329,Z329⟩,⟨(R u93 Z1494 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2486 u80 80),Z4139⟩,⟨⟨Z551,(R Z5658 u32 32),Z551,Z551⟩,Z1818,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4675⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6326 u16 16) u52 52) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2074,Z3352,Z4915⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5143 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,(R (R Z7173 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2318 109),Z3858⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z5473 u22 22) u102 102) u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1582 93),(R (R (R Z7476 u16 16) u52 52) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2518 113),(R Z4211 u32 32)⟩,⟨⟨Z580,(R (R Z5753 u102 102) u103 103),Z580,Z580⟩,Z1851,(R u113 Z2939 113),(R Z4771 u8 8)⟩,⟨⟨Z988,Z6410,Z988,Z988⟩,(R u106 Z2175 106),Z3462,(R Z4961 u22 22)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5222 u23 23),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1412,Z7309,Z1412,Z1412⟩,(R u109 (R u106 Z2362 106) 109),(R Z3979 u8 8)⟩,⟨⟨Z488,(R Z5527 u23 23),Z488,Z488⟩,⟨Z1659,(R (R Z7622 u52 52) u64 64),Z1659,Z1659⟩,(R u49 Z2589 49),(R Z4382 u23 23)⟩,⟨⟨(R Z614 u80 80),Z6034,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1870,(R u60 Z3055 60),(R (R Z4821 u8 8) u23 23)⟩,⟨⟨(R u93 Z1083 93),(R Z6578 u52 52),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2209,Z3641,(R (R Z5003 u32 32) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5089 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R (R Z6791 u16 16) u80 80),Z1254,Z1254⟩,Z2241,Z3719⟩,⟨⟨Z281,(R Z5263 u32 32),Z281,Z281⟩,⟨(R u29 Z1468 29),(R (R (R Z7438 u16 16) u52 52) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2460 u16 16) u64 64),(R Z4088 u102 102)⟩,⟨⟨Z531,(R (R Z5600 u32 32) u103 103),Z531,Z531⟩,⟨Z1770,(R Z7782 u52 52),Z1770,Z1770⟩,(R u113 Z2713 113),Z4572⟩,⟨⟨(R Z747 u16 16),(R Z6210 u52 52),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2001,(R u127 (R Z3263 u125 125) 127),(R (R Z4870 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5118 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1345,Z6858,Z1345,Z1345⟩,(R u106 Z2281 106),Z3764⟩,⟨⟨Z340,(R Z5438 u22 22),Z340,Z340⟩,⟨(R u29 Z1506 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2505 49),(R Z4148 u32 32)⟩,⟨⟨Z557,(R Z5675 u102 102),Z557,Z557⟩,Z1823,(R u56 Z2790 56),(R (R Z4740 u8 8) u32 32)⟩,⟨⟨Z927,(R (R Z6342 u16 16) u80 80),Z927,Z927⟩,(R (R Z2081 u103 103) u120 120),Z3375,(R Z4926 u32 32)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5159 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1389,(R (R (R Z7196 u16 16) u52 52) u80 80),Z1389,Z1389⟩,(R u109 Z2324 109),Z3863⟩,⟨⟨(R u1 Z415 1),(R (R Z5483 u22 22) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2532 49),(R Z4224 u103 103)⟩,⟨⟨(R Z590 u16 16),Z5774,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1857,(R u62 (R u60 Z2959 60) 62),(R Z4779 u8 8)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z6426 u52 52),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,(R u106 Z2183 106),Z3566,(R (R Z4971 u23 23) u103 103)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5227 u23 23) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1421 20),(R (R Z7403 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u45 Z2386 45),(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u106 Z495 106),(R (R Z5536 u23 23) u32 32),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7734,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2604 113),(R Z4435 u102 102)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6050,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R Z1920 u102 102) u103 103),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R Z4829 u8 8) u102 102)⟩,⟨⟨Z1140,Z6614,Z1140,Z1140⟩,Z2213,Z3651,Z5016⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19333 ok19333)
