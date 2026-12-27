import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s29524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 532511) (lf 9297933711458680799248) (lf 532511) (lf 532511)) (node (lf 12953559225) (lf 9298077843139431333934) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 7305793440084505690132) (lf 15906709733) (lf 15906709733))) (node (node (lf 40133315338245) (lf 734173610343907344) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044936279761125512) (lf 6420241640352802766872) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306155323589) (lf 1008911876090347584) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076637231) (lf 8707800041680603316260) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 783713206178758790) (lf 918821190502998046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579221) (lf 774706002561171486) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879364) (lf 140753327317100) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007731) (lf 1153055658179723332) (lf 1007731) (lf 1007731))) (node (node (lf 47832447049751) (lf 117653516124227) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 6715425585324827770924) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 8707601870102859120652) (lf 6510321749) (lf 6510321749)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 8264952072126085890064) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 864790089736650804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 9076861015148939018260) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 107212048023568) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856010252) (lf 7822203197156533583896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028331806791) (lf 1135030259721961544) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577896691) (lf 8707800042780114944038) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026940559) (lf 107213927022636) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 7527082316872943042590) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1153011673687425032) (lf 1761367) (lf 1761367)) (node (lf 1139544861982818492) (lf 1153056757825585222) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 118208171532423) (lf 123151745400899) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 864785691690139692) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 8559955861018387841038) (lf 1826911) (lf 1826911)) (lf 3375405))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 9298023783451228373008) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9298167918430513791028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 7674737329858134196246) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787531) (lf 783715955561054232) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594852390) (lf 9297978751853001097240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436465229) (lf 1062934733606715404) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576181) (lf 9002902921859335503928) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 98961281540148) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 9076680864566774104072) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 1153056760107286632) (lf 3195139) (lf 3195139))) (node (node (lf 3825410069) (lf 6420151563962208682000) (lf 3825410069) (lf 3825410069)) (node (lf 499765) (lf 9298167914032467279916) (lf 499765) (lf 499765)) (node (lf 17248821471) (lf 9002893891570336563214) (lf 17248821471) (lf 17248821471)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 3473785) (lf 4764852231) (lf 4764852231)) (node (lf 15637733541) (lf 9298113855443775946768) (lf 15637733541) (lf 15637733541)) (node (lf 15772262603) (lf 1008906378532208694) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 7305658340891777351716) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863536651) (lf 963859940656201752) (lf 43433863536651) (lf 43433863536651)) (node (lf 1433745) (lf 7896125281440327368728) (lf 1433745) (lf 1433745)) (node (lf 14027423888) (lf 936856485035114564) (lf 14027423888) (lf 14027423888)) (node (lf 13798700558169410289718) (lf 8707755023276515573828) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190661) (lf 918841539252813888) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 1134993975838097438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 1153049057083326472) (lf 1007711) (lf 1007711)) (lf 3326217)) (node (node (lf 172045) (lf 711647910793822224) (lf 172045) (lf 172045)) (node (lf 4228309039) (lf 9297978763947629002798) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 6051207677487115059220) (lf 1892515) (lf 1892515)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 4362330129) (lf 7527055287578597376016) (lf 4362330129) (lf 4362330129)) (node (lf 565315) (lf 1135002771931119662) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1153029266679037972) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 774698305241579536) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 774702703623634968) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 9298113881832055013440) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 1153035864822644772) (lf 7449976937) (lf 7449976937))) (node (node (lf 44531361898509) (lf 954849988058832926) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 9297933719155262193694) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509764628) (lf 8559928836122088685576) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 14020088513050675347516) (lf 8781587036667273412678) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84023517546408279848181766) (lf 138546787188803) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622745) (lf 810742496161595436) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1153030365653811212) (lf 6241820749) (lf 6241820749)) (lf 3490079))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 7527091316375616405520) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 9298023803242437673012) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577798375) (lf 6789140491931134230550) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 1008885487811190800) (lf 11476787339) (lf 11476787339)) (node (lf 12684992677) (lf 6715425574329711493144) (lf 12684992677) (lf 12684992677)) (node (lf 61029271330887) (lf 1008923970718318670) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880243) (lf 8707908129171172032550) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940553) (lf 1008913530458210348) (lf 14026940553) (lf 14026940553)) (node (lf 6936804533563976614036) (lf 8264952079822667284510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 7231952413996934955016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248936127) (lf 1153049061915164752) (lf 17248936127) (lf 17248936127))) (node (node (lf 7896026205551489900690) (lf 1008922871206674499) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 9298023798844391161900) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 6789140487533087719438) (lf 6376054863) (lf 6376054863)) (lf 3522861))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 963849490866438160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 7822284278442500816950) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 8560226081394077073430) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 864774695835664408) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 7822284261949826400280) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523123217) (lf 1098963531162615828) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104664330421) (lf 8707800052675719594040) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3556941843) (lf 1008905279020490804) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957911) (lf 954849988058873886) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101239449) (lf 8707754990291166740488) (lf 15101239449) (lf 15101239449)) (node (lf 3293443) (lf 1153056760375722092) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 684626313029550096) (lf 84122774184073) (lf 84122774184073)) (node (lf 1024061) (lf 7527082325669036064814) (lf 1024061) (lf 1024061)) (node (lf 1153045214564942032) (lf 1153030365788028942) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 15637880999) (lf 6346391613663047041048) (lf 15637880999) (lf 15637880999)) (node (lf 44535388872717) (lf 918839882200711232) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 7674674287159932289060) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370651179753903570950) (lf 1008913529116033048) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12953428113) (lf 1008889885857792024) (lf 12953428113) (lf 12953428113)) (node (lf 1728595) (lf 1044943975603830854) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8560226106682844512324) (lf 16577781943) (lf 16577781943))) (node (node (lf 810731505810817156) (lf 963875879145463872) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655861) (lf 8265105202209998159902) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844770111562) (lf 1153051256106614792) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3244303)) (node (node (lf 1279072875734794252) (lf 7895918111459421437968) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575583) (lf 7822284274044454305838) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 8707538824106122330132) (lf 1990851) (lf 1990851)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 794649) (lf 8264925050528321617936) (lf 794649) (lf 794649)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1153030366190682132) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 864780748316999696) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 7895981166252251250712) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 112155421147208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522370664) (lf 9076861023945032040484) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1140957193) (lf 1008895937332641822) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 783713201815928862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804037) (lf 7674512142180183867400) (lf 14832804037) (lf 14832804037)) (node (lf 141304224719085) (lf 8707908146763358076998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985504407) (lf 112163272900684) (lf 100615985504407) (lf 100615985504407)) (node (lf 499755) (lf 9297969755648862617644) (lf 499755) (lf 499755)) (node (lf 761933) (lf 1153035863212032012) (lf 761933) (lf 761933)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8264961079325340647440) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1135006070465953844) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 9002749780780306956310) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 1135014318145765392) (lf 42332338626571) (lf 42332338626571)) (node (lf 15906218125) (lf 810731501045317656) (lf 15906218125) (lf 15906218125)) (node (lf 100948774286038799349235726) (lf 9298167937122211463254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389566579) (lf 7305793459875714990136) (lf 8389566579) (lf 8389566579))) (node (node (lf 3422724115) (lf 107214061240366) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 7822239229252087496734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 8781478916191355863048) (lf 14430134471) (lf 14430134471)) (node (lf 140753462083774) (lf 9076870055333542608976) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1253401) (lf 1008923970718318659) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 7896125292435443646508) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 8560027918612425900046) (lf 1843423) (lf 1843423)) (lf 3457327))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 7822338300747308433424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 100060793208886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458493610) (lf 8707908120375079010326) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828891447050372) (lf 107212584845336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819226767) (lf 918817891968155672) (lf 12819226767) (lf 12819226767)) (node (lf 5436448841) (lf 936838892849070116) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 1153035866164822072) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 918821190637289502) (lf 135801968418967) (lf 135801968418967)) (node (lf 15034138776) (lf 8560226073697495678984) (lf 15034138776) (lf 15034138776)) (lf 3449251)) (node (node (lf 12416393367) (lf 7895891089861657165840) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 9297969756748374245422) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 9002947934765865107470) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 1908901) (lf 7084261376612771282968) (lf 1908901) (lf 1908901)) (node (lf 100344827939109294114947084) (lf 1008911876090298432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 8560172045895129923620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938927759) (lf 774708756708950046) (lf 96217938927759) (lf 96217938927759)) (node (lf 3691421747) (lf 9298122867041077215256) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 1062963871671484496) (lf 16309199059) (lf 16309199059)) (node (lf 7986913337) (lf 1153035866970128452) (lf 7986913337) (lf 7986913337))) (node (node (lf 954862087049461892) (lf 1135012670153392192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542169) (lf 7084333445201925619756) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 6051171644292049518604) (lf 1810587) (lf 1810587)) (lf 3162391)) (node (node (lf 105014031999119) (lf 6641602564839673528336) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564855) (lf 954858784151896110) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 7674584206371291693076) (lf 7315726437) (lf 7315726437)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 4362280977) (lf 7527082309176361648144) (lf 4362280977) (lf 4362280977)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1153035863748902932) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 107212047974416) (lf 10268778629) (lf 10268778629)) (node (lf 11068316684945203691532) (lf 7084333434206809341976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 138546787237960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317388120144) (lf 1153029267886997542) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 79724190736521) (lf 1134993975838007326) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025331) (lf 9297942726354516951070) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295802005) (lf 7674521149379438624776) (lf 14295802005) (lf 14295802005)) (node (lf 1153060609204256988) (lf 1153049061244076102) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 100615985488019) (lf 1135019264605519939) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007667) (lf 8264961094718503436332) (lf 1007667) (lf 1007667)) (node (lf 16980386013) (lf 9076861010750892507148) (lf 16980386013) (lf 16980386013)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 864770298527350800) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1135006070466002996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 7674728322658879438870) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 878288798956634136) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 819738699897421848) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 140747891343368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 1153029269094957112) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 1135002771931029550) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 7527136360068471586846) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967038103) (lf 7674728314962298044424) (lf 14967038103) (lf 14967038103)) (node (lf 17248821441) (lf 9003074085033454960744) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677910025) (lf 1135030259721961539) (lf 1677910025) (lf 1677910025)) (node (lf 4362575917) (lf 1135001672419491884) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 9076536752677232869390) (lf 1826975) (lf 1826975)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 963849490866487312) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532530700077023300) (lf 7896125297933001785398) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315693613) (lf 1153052356557783062) (lf 7315693613) (lf 7315693613))) (node (node (lf 43432789811215) (lf 83568118751256) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 1008889885857742872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 1107976776053604390) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896951) (lf 9076897063737167347768) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980840614172431630340) (lf 1008913531129298998) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 9298077834343338311710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 9076734907762302648328) (lf 761931) (lf 761931)) (lf 3383707)) (node (node (lf 828746454143238280) (lf 6420178585559972954128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 819750794927980590) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 8781713106670514438158) (lf 1876131) (lf 1876131)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 1515657) (lf 7822131139562495524888) (lf 1515657) (lf 1515657)) (node (lf 130306155323595) (lf 8265060184905422045248) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 8781541981979301953572) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 89620801454110) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 6715389548831227346974) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1071986464089030764) (lf 1744981) (lf 1744981)) (node (lf 206716105818168) (lf 1153049061109858372) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 47832447000599) (lf 10939383880) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 7822203208151649861676) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 7231862344203410636812) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 999903581552459926) (lf 7527046280379342618640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 918829986730311726) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8560117993903508357140) (lf 7315693605) (lf 7315693605)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 794655) (lf 6641611572038928285712) (lf 794655) (lf 794655)) (node (lf 17248559293) (lf 954858784151945262) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 7674728321559367811092) (lf 16443580645) (lf 16443580645))) (node (node (lf 9739988966106397196292) (lf 711647910458277904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1135012667535769664) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 8781587017975575740452) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 918841536971112478) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 7822194193255813709854) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544200348022960848916) (lf 140753327054956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007723) (lf 1153056757691367492) (lf 1007723) (lf 1007723))) (node (node (lf 84022336846697872777953286) (lf 123151745351715) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 7084360466799689891884) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 8707691942095406694412) (lf 6510321741) (lf 6510321741)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 9297969740255699828752) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 7822284277342989189172) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 1153051256911921172) (lf 7986798631) (lf 7986798631))) (node (node (lf 9814001136676590682123) (lf 954870333050617872) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 11611234469) (lf 7895990173451506008088) (lf 11611234469) (lf 11611234469)) (node (lf 44535523106831) (lf 1008918473160114252) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662547) (lf 9002947947960004640806) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 918841537910636588) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025301) (lf 810734799580200990) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 7674593206973476683784) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001711) (lf 8707908152260916215888) (lf 17249001711) (lf 17249001711))) (node (node (lf 118209782210711) (lf 123158389325902) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 7822284272944942678060) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 6051207674188580175886) (lf 6510338135) (lf 6510338135)) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 918813493921644560) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 864791188845625398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8560181045397803286550) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 810737553325326360) (lf 112709673787525) (lf 112709673787525)) (node (lf 11142328842320922066958) (lf 864774696171208728) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523155985) (lf 140747891376140) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706483601589) (lf 9076689898154307928120) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161436819) (lf 954862087988478004) (lf 14161436819) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 9298023791147809767454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255893) (lf 1153029265873731592) (lf 15101255893) (lf 15101255893)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 6641512492847125954576) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107765) (lf 6715425586424339398702) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 1153029266276384782) (lf 15101305041) (lf 15101305041)) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (node (lf 1515687) (lf 8265105194513416765456) (lf 1515687) (lf 1515687)) (node (lf 13758980235) (lf 9298113876334496874550) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 7674593222366639472676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863536647) (lf 963853888912908312) (lf 43433863536647) (lf 43433863536647)) (node (lf 12953444497) (lf 8265060162915189489688) (lf 12953444497) (lf 12953444497)) (node (lf 123159329734800) (lf 1044942876092203076) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880279) (lf 9002902928456405270596) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108257235077) (lf 105564055650368) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 7896161313535881281566) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 8781713103371979554824) (lf 680011) (lf 680011)) (lf 3391755)) (node (node (lf 499725) (lf 7526983229984559317008) (lf 499725) (lf 499725)) (node (lf 4228309023) (lf 864786790799114286) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 6789077440436839301140) (lf 1990891) (lf 1990891)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 6509813777) (lf 783705505234534416) (lf 6509813777) (lf 6509813777)) (node (lf 581699) (lf 7896161322331974303790) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 7674737328758622568468) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277830) (lf 783715955024183312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772000427) (lf 7527046284777389129752) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 8265105220901695832128) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 8707908128071660404772) (lf 7449944145) (lf 7449944145))) (node (node (lf 1140973577) (lf 954870333990141982) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864341) (lf 7084333437505344225310) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916741) (lf 8707502788712033533960) (lf 14295916741) (lf 14295916741)) (node (lf 14020088513050675216444) (lf 9002947965552190685254) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 87421443301523) (lf 138551552344136) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526425) (lf 7822230229749414133804) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 8560226075896518934540) (lf 8389369941) (lf 8389369941)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3473755) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 819734302253563920) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 98961281581108) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257863) (lf 7305649325995941199894) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 13624270987) (lf 13624270987)) (node (lf 11611185293) (lf 7084360455804573614104) (lf 11611185293) (lf 11611185293)) (node (lf 52232104501263) (lf 1135024762163740750) (lf 52232104501263) (lf 52232104501263)) (node (lf 16309182643) (lf 1153049059096592422) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 1135014320024813612) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 9297969747952281223198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419007622332438) (lf 7305739390291907379208) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577847487) (lf 8781713142954398154832) (lf 16577847487) (lf 16577847487))) (node (node (lf 7896026202252887867526) (lf 1008922877850550356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 954857684640268332) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 7231862345302922264590) (lf 6376054815) (lf 6376054815)) (lf 3359023))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 1008885487811231760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 8707800033984021921814) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 878307490654584856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452175) (lf 7896071238244798824472) (lf 11745452175) (lf 11745452175)) (node (lf 6510223439) (lf 140747891441684) (lf 6510223439) (lf 6510223439)) (node (lf 134705544077493) (lf 8781587028970692018232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704425491) (lf 1008913530995081268) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669491) (lf 963857187447832606) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034138836) (lf 9002902895471056437256) (lf 15034138836) (lf 15034138836)) (node (lf 3326211) (lf 1153056760912593012) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462613) (lf 7526956208386795044880) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 810743595673223214) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 8560226076996030562318) (lf 843877) (lf 843877)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 15637733513) (lf 6420178589958019465240) (lf 15637733513) (lf 15637733513)) (node (lf 100344827939109294114947140) (lf 105558351347776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 8560118002699601379364) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370723237347941498886) (lf 1134996726496591896) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1581201) (lf 1134990677303214104) (lf 1581201) (lf 1581201)) (node (lf 5839167571) (lf 1062958374113345606) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 8707800059272789360708) (lf 16577650871) (lf 16577650871))) (node (node (lf 954846693886673028) (lf 1008911880586788928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 9298122870339612098590) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 1153052355618258952) (lf 1827037) (lf 1827037)) (lf 3424531)) (node (node (lf 1302559) (lf 8264852992934283558928) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 1153003977911222292) (lf 1990819) (lf 1990819)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 532497) (lf 9297942718657935556624) (lf 532497) (lf 532497)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 8560226080294565445652) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268778631) (lf 878307490117713936) (lf 10268778631) (lf 10268778631)) (node (lf 24741897609229) (lf 8264916047727113371672) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 116553870327880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 7674674288259443916838) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44531361882121) (lf 1008893184392585246) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 7822203200455068467230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482325) (lf 8707529810309797806088) (lf 16443482325) (lf 16443482325)) (node (lf 141304224653533) (lf 8781695123058330501190) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118208171548823) (lf 963882476215304259) (lf 118208171548823) (lf 118208171548823)) (node (lf 516147) (lf 7084369473998944649260) (lf 516147) (lf 516147)) (node (lf 1024093) (lf 8707908114877520871436) (lf 1024093) (lf 1024093)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 9297978747454954586128) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47834058006599) (lf 918833285265195060) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 7674674279463350894614) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020005387) (lf 711652306357305368) (lf 3020005387) (lf 3020005387)) (node (lf 8707709974640019669132) (lf 8264952076524132401176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 129752774959212) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7852679253) (lf 7674728341350577111096) (lf 7852679253) (lf 7852679253))) (node (node (lf 5570207763) (lf 918829986596020270) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 9076626821371245559816) (lf 16577650899) (lf 16577650899)) (node (lf 135255903944894) (lf 1153052360450097232) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1677910037) (lf 1008923977362178134) (lf 1677910037) (lf 1677910037)) (node (lf 855787295240175770) (lf 8265060173910305767468) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321375) (lf 8707601871202370748430) (lf 15101321375) (lf 15101321375)) (lf 3506479))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 8265060158517142978576) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 963870381587365942) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1153049058022850582) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 918817891968114712) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452239) (lf 83568118792216) (lf 16040452239) (lf 16040452239)) (node (lf 6510223437) (lf 936838890701586468) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 1153049060304551992) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3556941829) (lf 864791188510081078) (lf 3556941829) (lf 3556941829)) (node (lf 135802505322663) (lf 7822338308443889827870) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034122392) (lf 8707800026287440527368) (lf 15034122392) (lf 15034122392)) (lf 3482023)) (node (node (lf 10268876937) (lf 8264825971336519286800) (lf 10268876937) (lf 10268876937)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1153035863346249742) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 12416491657) (lf 711652308840333336) (lf 12416491657) (lf 12416491657)) (node (lf 100344827939107644646129676) (lf 1135012667535720512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413930401964) (lf 1153029267752779812) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911371) (lf 864780749256523806) (lf 96217938911371) (lf 96217938911371)) (node (lf 3557187603) (lf 9298167903037351002136) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 140751448268880) (lf 14295916691) (lf 14295916691)) (node (lf 7986815033) (lf 8707908145663846449220) (lf 7986815033) (lf 7986815033))) (node (node (lf 954862087250813060) (lf 1135012667535679552) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543157) (lf 783720897994670124) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 8707529812508821061644) (lf 1827027) (lf 1827027)) (lf 3277079)) (node (node (lf 122606218043535) (lf 6715389541134645952528) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 963865983540854830) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 8560027921910960783380) (lf 7852597349) (lf 7852597349)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 6509764625) (lf 810727102998806544) (lf 6509764625) (lf 6509764625)) (node (lf 46734412161093) (lf 8264961099116549947444) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 8707908119275567382548) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268844169) (lf 918813493921603600) (lf 10268844169) (lf 10268844169)) (node (lf 11068532865973856059428) (lf 783709902878392344) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898083468) (lf 1135023662652096584) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 7674737338654227218470) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 1135014319085289502) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573477) (lf 6715425577628246376478) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416725) (lf 8707538817509052563464) (lf 16443416725) (lf 16443416725)) (node (lf 1153060609204256956) (lf 9076861042636729712710) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 118208171532435) (lf 1135019269370642508) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007659) (lf 9297978762848117375020) (lf 1007659) (lf 1007659)) (node (lf 14832804045) (lf 1153051256375050252) (lf 14832804045) (lf 14832804045)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 7822284257551779889168) (lf 12148056197) (lf 12148056197)) (node (lf 126458200121538) (lf 7896161325630509187124) (lf 126458200121538) (lf 126458200121538)) (node (lf 1908841) (lf 8560172038198548529174) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 774708756306296856) (lf 3020005381) (lf 3020005381)) (node (lf 34637770711055) (lf 7527091320773662916632) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 698136016963354636) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 7674737348549831868472) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 864777995108745246) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 8560172030501967134728) (lf 16577650887) (lf 16577650887)) (node (lf 141304224555201) (lf 9076861061328427384936) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3825410071) (lf 1135030264486920288) (lf 3825410071) (lf 3825410071)) (node (lf 532541) (lf 8265096202707324796972) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1153012773601722382) (lf 1843297) (lf 1843297)) (lf 3522869))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 1008885487811280912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077023240) (lf 8265060179407863906358) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8389501005) (lf 1153055655092715542) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863553039) (lf 954852741401444376) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433773) (lf 1134990677303164952) (lf 1433773) (lf 1433773)) (node (lf 5436416017) (lf 140748629696550) (lf 5436416017) (lf 5436416017)) (node (lf 7986798679) (lf 1153055657374416952) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516071190675) (lf 1135007169977540662) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 954849988058923038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 1153035862943596552) (lf 1007709) (lf 1007709)) (lf 3178761)) (node (node (lf 1302683) (lf 6641539514444890226704) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 7822239238048180518958) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 9076861011850404134926) (lf 1925351) (lf 1925351)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 734170311808974864) (lf 13356032135) (lf 13356032135)) (node (lf 1908921) (lf 7895918115857467949080) (lf 1908921) (lf 1908921)) (node (lf 130305886871749) (lf 9298077853035035983936) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 9002902910864219226148) (lf 7449960495) (lf 7449960495))) (node (node (lf 783705509597364358) (lf 86866250981406) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 7084324430306089467934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 1099008061853302892) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716105719864) (lf 9003074065242245660740) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 30238650327059) (lf 5235081283) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 7895990184446622285868) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 7305649320498383061004) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 999903581552459918) (lf 7822194185559232315408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592313) (lf 7822338317239982850094) (lf 4362592313) (lf 4362592313)) (node (lf 7852564549) (lf 8707691946493453205524) (lf 7852564549) (lf 7852564549)) (lf 3440973))))) (node (node (node (node (node (lf 155659) (lf 3408207) (lf 155659) (lf 155659)) (node (lf 4362330137) (lf 7084333429808762830864) (lf 4362330137) (lf 4362330137)) (node (lf 17248559289) (lf 963865983540903982) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 8560172037099036901396) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760533807327459983364) (lf 878288798419763216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 6715389545532692463640) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301325) (lf 7896161332227578953792) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 9002947946860493013028) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 86866653634590) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 7895981169550786134046) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 140753998405750) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 8560226107782356140102) (lf 2072701) (lf 2072701))) (node (node (lf 84023517438318590189256710) (lf 123151745351747) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 810742495758942252) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 8781478918390379118604) (lf 8389402717) (lf 8389402717)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7084369458605781860368) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 7896071253637961613364) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1153055654958497812) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 963859940119330832) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 8264925054926368129048) (lf 11611234445) (lf 11611234445)) (node (lf 61028331806735) (lf 8265105227498765598796) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 9076734924254977064998) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 94568939372588) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859460773) (lf 7822230222052832739358) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672326) (lf 8707610875103090622472) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001695) (lf 9003056057440805912656) (lf 17249001695) (lf 17249001695))) (node (node (lf 6715326495144419672198) (lf 138546787237955) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 7896071249239915102252) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 7674521152677973508110) (lf 6510338127) (lf 6510338127)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 30239724199943) (lf 79170072281104) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 7527136373262611120182) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 8707754997987748134934) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 819744752580083736) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142328850567594852366) (lf 7527136356769936703512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412361) (lf 1062934733740933134) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461525) (lf 1153030368606601272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 954862082686738484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 918821190503039006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150809) (lf 7674737322161552801800) (lf 14430150809) (lf 14430150809)) (node (lf 3260675) (lf 9076897092324469669996) (lf 3260675) (lf 3260675))) (node (node (lf 3825410057) (lf 6715299469142098378768) (lf 3825410057) (lf 3825410057)) (node (lf 499757) (lf 7084360467899201519662) (lf 499757) (lf 499757)) (node (lf 17248821469) (lf 7674737325460087685134) (lf 17248821469) (lf 17248821469)) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (node (lf 1368201) (lf 9298122862643030704144) (lf 1368201) (lf 1368201)) (node (lf 1053954476615417994) (lf 9298122883533751631926) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 8560036937906308562980) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 1008895936929988632) (lf 43433863667727) (lf 43433863667727)) (node (lf 1581229) (lf 9298077831044803428376) (lf 1581229) (lf 1581229)) (node (lf 15034097808) (lf 1062957274601717828) (lf 15034097808) (lf 15034097808)) (node (lf 16577880247) (lf 9076689904751377694788) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136316053) (lf 105558351306816) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 8265096195010743402526) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007699) (lf 9003074032256896827400) (lf 1007699) (lf 1007699)) (lf 3195149)) (node (node (lf 761869) (lf 711647911196475408) (lf 761869) (lf 761869)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 7674521155976508391444) (lf 1925315) (lf 1925315)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 204817) (lf 7822203192758487072784) (lf 204817) (lf 204817)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 8560181044298291658772) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143287027277828) (lf 810737552788455440) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15772016811) (lf 774702704026288152) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 9298122889031309770816) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 9003056033251550101540) (lf 7315726417) (lf 7315726417))) (node (node (lf 44531361898505) (lf 963857187447791646) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 783713201413275678) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416787) (lf 1152999579059339272) (lf 16443416787) (lf 16443416787)) (node (lf 14020088513050138345532) (lf 9076734941847163109446) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615582834835) (lf 112161125417036) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 7896017206044386557996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761941) (lf 8707800028486463782924) (lf 761941) (lf 761941)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 7822239221555506102288) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 954862082686779444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 7674584207470803320854) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 1134996725959720976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218149) (lf 810731500642664472) (lf 15906218149) (lf 15906218149)) (node (lf 61028197523471) (lf 1135030259721961550) (lf 61028197523471) (lf 61028197523471)) (node (lf 1108019665060905138) (lf 9076861025044543668262) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1204243) (lf 864786796906020910) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 7084369466302363254814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 7674674271766769500168) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140753999085790) (lf 9003074071839315427408) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 7896026205551489900678) (lf 1135023665269669972) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 1008900880974020652) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 7305649321597894688782) (lf 6375989279) (lf 6375989279)) (lf 3408175))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1134986279256653840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 8265006136212335362102) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 9076734915458884042774) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 89620398800920) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745419407) (lf 8265006119719660945432) (lf 11745419407) (lf 11745419407)) (node (lf 53331750412305) (lf 1062934734277804054) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135041812513980628) (lf 9002947957855609290808) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3556974613) (lf 1135006073083625524) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669463) (lf 1008893184392626206) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159665344664) (lf 9076689871766028861448) (lf 123159665344664) (lf 123159665344664)) (lf 3350935)) (node (node (lf 10268893333) (lf 684626313432203280) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 8707800029585975410702) (lf 843843) (lf 843843)) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 1515685) (lf 6641539518842936737816) (lf 1515685) (lf 1515685)) (node (lf 100344237589254090412032012) (lf 954868679756546112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 7305793448880598712356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87420906365067) (lf 1134990677303123992) (lf 87420906365067) (lf 87420906365067)) (node (lf 105564794618000) (lf 9298113859841822457880) (lf 105564794618000) (lf 105564794618000)) (node (lf 7718215763) (lf 140750777180230) (lf 7718215763) (lf 7718215763)) (node (lf 1112522164304265398) (lf 9002947964452679057476) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954862087250813074) (lf 1008911876090257472) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543159) (lf 9298167906335885885470) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1153055654153191432) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 2080563215) (lf 9297870661063897497616) (lf 2080563215) (lf 2080563215)) (node (lf 12819292335) (lf 8265006131814288850990) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 7231862348601457147924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 794641) (lf 7084360451406527102992) (lf 794641) (lf 794641)) (node (lf 1663171) (lf 9298167915131978907694) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 8707800032884510294036) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 89619861930000) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124849165) (lf 9297933715856727310360) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 117653516173384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522370640) (lf 1153022670817132582) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 5435957261) (lf 1008913529518686238) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 7895990176750040891422) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832803989) (lf 1153002877594271752) (lf 14832803989) (lf 14832803989)) (node (lf 141304224653501) (lf 9003056051943247773766) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100615582834823) (lf 1008918473160097859) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 819749695013699628) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 1153049057351761932) (lf 15101305045) (lf 15101305045)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 864770298124697616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1153022669743390742) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020038157) (lf 734173610880778264) (lf 3020038157) (lf 3020038157)) (node (lf 1433647) (lf 9297969744653746339864) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1044920334828765192) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566565) (lf 8560172056890246201400) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422740499) (lf 1008901980485607470) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 1153022668803866632) (lf 14430134423) (lf 14430134423)) (node (lf 17249050849) (lf 1153055658985029712) (lf 17249050849) (lf 17249050849))) (node (node (lf 13745439023113) (lf 1135024762163740739) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 963864884029276204) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 8781388847497343172622) (lf 1827031) (lf 1827031)) (lf 3522863))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 12282290311) (lf 9298077826646756917264) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 1008906378532159542) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 9076861016248450646038) (lf 7315742797) (lf 7315742797))) (node (node (lf 1171471) (lf 918841536568459288) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 954846689523990552) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 1062939682415673380) (lf 5436448785) (lf 5436448785)) (node (lf 1135041811574325428) (lf 9076861034940148318264) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704425477) (lf 954863182198366262) (lf 5704425477) (lf 5704425477)) (node (lf 135801968320663) (lf 7896125284738862252062) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 8781587002582412951560) (lf 778333) (lf 778333)) (lf 3514795)) (node (node (lf 12416393365) (lf 9297843639466133225488) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 819750794525327406) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 8707908115977032499214) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 15637880997) (lf 7526983234382605828120) (lf 15637880997) (lf 15637880997)) (node (lf 100344827939109294114897932) (lf 918839882334961728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 7674737337554715590692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 864777994370547742) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1062977065811017832) (lf 14430134419) (lf 14430134419)) (node (lf 7852597305) (lf 9003056050843736145988) (lf 7852597305) (lf 7852597305))) (node (node (lf 1237015) (lf 112155286896707) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 1153002877862707212) (lf 1827019) (lf 1827019)) (lf 3424537)) (node (node (lf 855771350710796430) (lf 7084324422609508073488) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564847) (lf 1008901980485648430) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 8560036929110215540756) (lf 7047258181) (lf 7047258181)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 6510092305) (lf 7822230214356251344912) (lf 6510092305) (lf 6510092305)) (node (lf 46734143692805) (lf 9297978767246163886132) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927751) (lf 9003056024455457079316) (lf 7449927751) (lf 7449927751))) (node (node (lf 684626317392527492) (lf 918841536031588368) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532857727317475340) (lf 7527055291976643887128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523139655) (lf 1008923970718318664) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986913395) (lf 1153030367398641702) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697059469) (lf 783720904101576748) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573461) (lf 7084360459103108497438) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 1153003977105915912) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609204125884) (lf 1153051260267364422) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 118209782145171) (lf 116553870327875) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104751533025017898) (lf 864785691287486508) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 9076897039547911536652) (lf 16980353237) (lf 16980353237)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 7896071233846752313360) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661100425350) (lf 8265105214304626065460) (lf 117661100425350) (lf 117661100425350)) (node (lf 860233) (lf 8707745990788493377558) (lf 860233) (lf 860233))) (node (node (lf 5167751181) (lf 878296495538143256) (lf 5167751181) (lf 5167751181)) (node (lf 61026049777679) (lf 819738700300075032) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 738675560435449868) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329169461) (lf 8560181064089500958776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 864790095440904244) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 7822284265248361283614) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430036119) (lf 8707745983091911983112) (lf 14430036119) (lf 14430036119)) (node (lf 141304157438144) (lf 1153051262549065832) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301641) (lf 5829855753602429288464) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 8265105209906579554348) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 7305739393590442262542) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359031))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 1368229) (lf 1134986279256702992) (lf 1368229) (lf 1368229)) (node (lf 1663051) (lf 9298077847537477845046) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1153056754604359702) (lf 8389500973) (lf 8389500973))) (node (node (lf 25840603750411) (lf 954846689523949592) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953444525) (lf 918817892102406168) (lf 12953444525) (lf 12953444525)) (node (lf 6510223377) (lf 1062950677531951160) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 7674737355146901635140) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235091) (lf 105564055601216) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 963857187447881758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 8707908112678497615880) (lf 778323) (lf 778323)) (lf 3211529)) (node (node (lf 1269907) (lf 6715326490739862650896) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1153051256509267982) (lf 1990887) (lf 1990887)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 684626312694005776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908873) (lf 8264852997332330070040) (lf 1908873) (lf 1908873)) (node (lf 112713566560397) (lf 954868679756595264) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 1153030367264423972) (lf 7449927727) (lf 7449927727))) (node (node (lf 783713206245908618) (lf 107212987498526) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 774706002158518302) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1108015261108060268) (lf 51132995510293) (lf 51132995510293)) (node (lf 206715971502136) (lf 9076861041537218084932) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47830836371475) (lf 13086867528) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974297) (lf 8264925065921484406828) (lf 101717107974297) (lf 101717107974297)) (node (lf 999920077649821850) (lf 7674584201973245181964) (lf 999920077649821850) (lf 999920077649821850)) (lf 3473693)) (node (node (lf 253977) (lf 7895981161854204739600) (lf 253977) (lf 253977)) (node (lf 1441187619047702584) (lf 7896125293534955274286) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 9002839851673342902292) (lf 7852564517) (lf 7852564517)) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509813785) (lf 783705504831881232) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151800) (lf 1008901980485697582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 8707745989688981749780) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 774708755769425936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 7084324427007554584600) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 8265096213702441074752) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 9076734923155465437220) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973581) (lf 954852741804097566) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 8264916051025648255006) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 8707493781512778776584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675347548) (lf 8707800060372300988486) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517546404981246148614) (lf 123158389325896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 7527082324569524437036) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 7674737324360576057356) (lf 794717) (lf 794717)) (lf 3473695))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 819734301850910736) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 8265006135112823734324) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 6125057705276382412822) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 1008895936393117712) (lf 11476770955) (lf 11476770955)) (node (lf 15906218155) (lf 9297942723055982067736) (lf 15906218155) (lf 15906218155)) (node (lf 61028197556295) (lf 9298167931624653324364) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 1153035864956862502) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940557) (lf 1008900880973979692) (lf 14026940557) (lf 14026940557)) (node (lf 134702322458773) (lf 7896017198347805163550) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 1153012773199069192) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248936159) (lf 9076843033735778336848) (lf 17248936159) (lf 17248936159))) (node (node (lf 7895918115861830975622) (lf 963886874261880899) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 6125057700878335901710) (lf 6510338079) (lf 6510338079)) (lf 3506477))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 954842291477479440) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 864791189248278582) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1153030366324899862) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567594819598) (lf 864774696573861912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465225) (lf 1062934734143586324) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461493) (lf 8560226100085774745656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 963869282075697204) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 86866653675550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101255833) (lf 8560181037701221892104) (lf 15101255833) (lf 15101255833)) (node (lf 3285391) (lf 1153055660864077932) (lf 3285391) (lf 3285391))) (node (node (lf 10330428896601853558792) (lf 7084234350616960499728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107757) (lf 810743595270570030) (lf 8389107757) (lf 8389107757)) (node (lf 17248821457) (lf 9002902898769591320590) (lf 17248821457) (lf 17248821457)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 1908903) (lf 9298167898639304491024) (lf 1908903) (lf 1908903)) (node (lf 1679437) (lf 9298167919530025418806) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 7305739405685070168100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81604190059559036492267526) (lf 1008889885857701912) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1417361) (lf 963853888912998424) (lf 1417361) (lf 1417361)) (node (lf 123159329734800) (lf 936857584546742342) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781975) (lf 1153030369411907652) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 954868679756505152) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 9298113863140357341214) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 9076861008551869251592) (lf 1007691) (lf 1007691)) (lf 3162383)) (node (node (lf 4093812749) (lf 7822131135164449013776) (lf 4093812749) (lf 4093812749)) (node (lf 12953575607) (lf 864786791201767470) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 8559964871516177481748) (lf 1925283) (lf 1925283)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 532505) (lf 7895990169053459496976) (lf 532505) (lf 532505)) (node (lf 680003) (lf 9298113871936450363438) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 8707754996888236507156) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 819744752043212816) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 7822194189957278826520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629901) (lf 9298167925027583557696) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657385143260479568) (lf 1153049058962374692) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5435957263) (lf 1008893184392323102) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 7527055295275178770462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916693) (lf 6789068426640514777096) (lf 14295916693) (lf 14295916693)) (node (lf 114852565098911132447113276) (lf 1153035867104346182) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87421443301511) (lf 112155421147203) (lf 87421443301511) (lf 87421443301511)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 8781587004781436207116) (lf 8389369933) (lf 8389369933)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 7896026197850478526480) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 1008905279020531764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 8560027923010472411158) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 1134986279256612880) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 7527082313574408159256) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929465414) (lf 9298167936022699835476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 1153055656166457382) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 864786790463569966) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 819741998432305182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 8707691939896383438856) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753998954686) (lf 9076861048134287851600) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 7896026205551422750854) (lf 1135023662652096579) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 1135001672419442732) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 7674584203072756809742) (lf 15101321431) (lf 15101321431)) (lf 3440943))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 918813494055895056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 9298023804341949300790) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1153035863883120662) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 83567716098072) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452263) (lf 9298023787849274884120) (lf 16040452263) (lf 16040452263)) (node (lf 5436465169) (lf 140747891458070) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513980596) (lf 9076734934150581715000) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704458261) (lf 1135006070465912884) (lf 5704458261) (lf 5704458261)) (node (lf 135801968418983) (lf 1134993975838048286) (lf 135801968418983) (lf 135801968418983)) (node (lf 14363033752) (lf 1153030365385375752) (lf 14363033752) (lf 14363033752)) (lf 3416479)) (node (node (lf 10268893321) (lf 7822104113566684741648) (lf 10268893321) (lf 10268893321)) (node (lf 16980123837) (lf 8264952088618760306734) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 8781587005880947834894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 1351817) (lf 6715326495137909162008) (lf 1351817) (lf 1351817)) (node (lf 100344827885064449117683724) (lf 963875879145504832) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598572) (lf 7674728330355460833316) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87420906365063) (lf 1135014318682636312) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1044949473161969744) (lf 14430150867) (lf 14430150867)) (node (lf 7986913385) (lf 9076734940747651481668) (lf 7986913385) (lf 7986913385))) (node (node (lf 7822230218758660702340) (lf 1008913531800387648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 6715398563727063498796) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 1153056753664835592) (lf 1810635) (lf 1810635)) (lf 3277077)) (node (node (lf 10551960982613777367054) (lf 6420241635954756255760) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292319) (lf 9298023799943902789678) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 7305649324896429572116) (lf 1876069) (lf 1876069)) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 794689) (lf 810727102596153360) (lf 794689) (lf 794689)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 9002947938064399990804) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907717) (lf 79169669586960) (lf 9731907717) (lf 9731907717)) (node (lf 59926403915789) (lf 6715398552731947221016) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 123151745400904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522337872) (lf 7674728331454972461094) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 5435957257) (lf 1134996726899245086) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443416773) (lf 6789077433839769534472) (lf 16443416773) (lf 16443416773)) (node (lf 139104664527037) (lf 9076843028238220197958) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118209782161559) (lf 1008918479804039244) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 7896026213243641315372) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 9003074034455920082956) (lf 15101305037) (lf 15101305037)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 7527136352371890192400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 1008905279020580916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 7305793441184017317910) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167521805) (lf 711652308504789016) (lf 5167521805) (lf 5167521805)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1062934733338279944) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566549) (lf 9076680890955053170744) (lf 8389566549) (lf 8389566549))) (node (node (lf 10109185075051545919507) (lf 1008913530592428078) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 31339772796967) (lf 864777994706092062) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967038151) (lf 7305793433487435923464) (lf 14967038151) (lf 14967038151)) (node (lf 17249050817) (lf 1153056758496673872) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759301653) (lf 1135030262339436640) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575925) (lf 1008900880974069804) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 9002749776382260445198) (lf 14967038111) (lf 14967038111)) (lf 3391797))) (node (node (node (lf 1543577607) (lf 3277175) (lf 1543577607) (lf 1543577607)) (node (lf 15503646887) (lf 954842291477528592) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 1135007169977581622) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 1153051257046138902) (lf 7315742765) (lf 7315742765))) (node (node (lf 25840603766799) (lf 89620398850072) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 963853888912949272) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 1062940781927301158) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 1153051259327840312) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 1008906378532118582) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 8265060166213724373022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 9002947931467330224136) (lf 761939) (lf 761939)) (lf 3547567)) (node (node (lf 12416393353) (lf 6346391609265000529936) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671898681516) (lf 7527091332868290822190) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 1153049057485979662) (lf 1876163) (lf 1876163)) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 15637717129) (lf 711652309242986520) (lf 15637717129) (lf 15637717129)) (node (lf 114912724082885) (lf 7896125303430559924288) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 8560181053094384680996) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6420178585566483398790) (lf 878307491057238046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 6641602572536254922782) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 140753058881640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 206716105818216) (lf 9076843027138708570180) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 47830836387863) (lf 112163272884296) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 783720898397323308) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 6051207673089068548108) (lf 1826971) (lf 1826971)) (lf 3375389)) (node (node (lf 999886538786652302) (lf 774698305577123856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564831) (lf 1135002771931070510) (lf 1564831) (lf 1564831)) (node (lf 7047258149) (lf 7674674278363839266836) (lf 7047258149) (lf 7047258149)) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 7896017190651223769104) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 864790089333997620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 1153049057888632852) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 79170072240144) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059404) (lf 783709903281045528) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523139599) (lf 1135024762163740744) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395719213236274) (lf 8560226090190170095654) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956873) (lf 864785697394393132) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447573) (lf 810734799177547806) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 7674584199774221926408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153060608667254972) (lf 1153055658313941062) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 100615985488007) (lf 117653516173379) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 7527136367765052981292) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 6051198666989325418510) (lf 16980353229) (lf 16980353229)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 8265006115321614434320) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457193447558) (lf 9298122882434240004148) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638249700) (lf 1153029266813255702) (lf 15638249700) (lf 15638249700))) (node (node (lf 81000834017446539126980612) (lf 783709901133471768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 8264961083723387158552) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750412365) (lf 882790748511567884) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576213) (lf 8781541992974418231352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 98966985883700) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 7896071241543333707806) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650839) (lf 9002893888271801679880) (lf 16577650839) (lf 16577650839)) (node (lf 3162371) (lf 1153052362060709992) (lf 3162371) (lf 3162371))) (node (node (lf 1677893641) (lf 6346364587667236257808) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 9298122878036193493036) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 7674674275065304383502) (lf 15101321425) (lf 15101321425)) (lf 3408183))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 12416508069) (lf 7896161305839299887120) (lf 12416508069) (lf 12416508069)) (node (lf 5302231115) (lf 963870381587415094) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 6789149506826970382372) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789794827) (lf 954870333587488792) (lf 43432789794827) (lf 43432789794827)) (node (lf 1581231) (lf 7822338305145354944536) (lf 1581231) (lf 1581231)) (node (lf 123709085556881) (lf 891820488761327684) (lf 123709085556881) (lf 123709085556881)) (node (lf 65428660084791) (lf 8560181070686570725444) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 117110136283283) (lf 105557948653632) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1008893184392675358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 9076842994153359736840) (lf 778315) (lf 778315)) (lf 3293449)) (node (node (lf 1269899) (lf 7084261372214724771856) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 8264961095818015064110) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1153055654555844622) (lf 1892547) (lf 1892547)) (lf 3195205))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 1122313) (lf 1122313)) (node (lf 15637880969) (lf 9297870665461944008728) (lf 15637880969) (lf 15637880969)) (node (lf 121510062301381) (lf 963875879145553984) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 8560226089090658467876) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206245908614) (lf 918823944785068062) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638579237) (lf 7527046288075924013086) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1108015258960576620) (lf 64327135043605) (lf 64327135043605)) (node (lf 1024123) (lf 1153051260133146692) (lf 1024123) (lf 1024123))) (node (node (lf 47830836371463) (lf 116553870278723) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526455) (lf 9297942734051098345516) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 8560027917512914272268) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 253969) (lf 8264916043329066860560) (lf 253969) (lf 253969)) (node (lf 17248559295) (lf 8265060175009817395246) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 1153022669609173012) (lf 6778560549) (lf 6778560549)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p29524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432603d8fc8a18f1a8430785eca18b183c28b90389ecb10447b250c380ae061c0018088a18306e404450bf868242ba85ec02d005235f285dc40b086e061485287e8a17318842918436a16f20b43af435f8c6a01bc220435d86ba0e9c1af50b580ba07b40c25011843e4042857c221215d21563cc876990aa1da2859c009034d42c6110824d20a20222857c61b00c6093a856c413087542ae110812f036e0cec12790a9830e429e3cd90a590861dca199c075087d0cbe19983a1065d428e29d843aa143181431f509f877a0edc1dc8b908dab15ac0d6c3f10e5d06a60d6801503511b4609c81688cef1b542ea86d08ce719dc2e98672a13b0e7c39a8730a1371bfc2c780b92006198414f909990e61e9642687a4a12f1ae435d8c888f531f6c3d4486d8d721c24436887310de213442387a50d2a045414f50958f2a1f9412680db20c1424e14282c4a123184c120508f899e1552846c2c510da21bc3d6508b814a0322844c6a10d9d421e05c8d8c84b70fbc1f9825aa10b0fb41ab50838272069a840c4cf01b619fc6e7478d8442417c3f387eb10d220b43c6879d046e0da4127507f814a03da83ec5b903f541ee7cd83b30d520bea83cc6a10da540a61ce902910d53e2e0ed8f8b0af941de31b825aa0eb03ec14480a5056541ce10a90728f9b0e743ed87cc8f83217c3e05073841a07fc53e4fff842a3ffa838c213041a07fc538506f814a032a836c1df01951ab627886aca0d7029407c506984520a24012504380b6410a833c33d049d419615a8686a0c7005c2f650618c4a417e2058434a0bb1044216800b08c9416e08880869a13043c6845059809a05aa82bc72907651d1e3a388570dc1415611081b90682020c829c24f20a303fc3ad504f828214d427b504da09a288c35b8a1ca09b1ae435d8a60a097021c824c78d208f21a43ae50458a1615f2820d0332082021a821c40b086a021c3f2904190ce1d6a81fc4a3148940f6280903b90e2204e42f88129eaf1bfc7ab50398822010c21750378bda1a9c2be50338816088481950358b761cf2819c7950fca093c36e8436a0630b6c343502f809a10ba816c2e7146940ae1b78377188540a643c87c6a04f0f741fe485d90e21be43a8c75110b940961de8708a047102420f502190ce1f9280fc20314d508d610f8234a03b277c0fe89c68e131bfc3844de3837e06e40e28de2a03726f410089c6a0330ac433747078dfe1c1a80bc6ff07861c2280ac6270c7d404e20485f508a2107a351c6a30af9404618385f7006e08da807c6c90e39403609c816aa0170fdc0fc40d38b720fdc39840cf819e002c0694f6987de3da2804c5b50dd61cba35fc6c50d7e17b2801c3c70cc21c320fcc1db03f115661f585b10e721cbc31783cf0b321c7c322817288eb16c4801446f88de156423a50078b0216f2802c58f0cb63d5a801c73920030fac39847859f661e127ffc20d04262b327fec59f0e3d05ce38e871f0d4218242f6416d82da00340b94ffb809a10aa3a1c0070e861d022a0c0790a811dd642f87748a83104c2a084438c6a110a7fcc60508513fde2fb82349feb104c7ec4ff38a7611027f8c3551fbd3fbe17a83589fdb0c2c7424feb8036069a7f4c29105d93f9e09c81aa9fbb104c7ee4fe588220894027802489df13bc2be4fe38c26013c21647e1905a1f827f0c8690f193f7e35086ec9fbb14f421e4fdb8c563f427ecc53d08811e4e29d86ec8e9b1d343c94fd7804a02b60ef80ac9fab02ac07c4fd3882610f27e8c413087d3f262098fc89f9f164c2c38bc09f9b12c43c3c7530f0d3f2e12d86330c6e1cca7e4c639087d3f1e113825a9007200c43c882e82bb05740b180249f8b178c3674fc38826110a7e0c4130c72110a7dfc7a11f7b21e4401476f90861dba3ddc6a10d991d5e3ab87ba9f7716641e9871e903721a43ef480990f2206a3a9c75310111e8e43787a29f733d4c4184fb7903621e44354fb59f6214ba411c83910453ece3a8881e9f63208c41c87c28ef71ee442f877a9f5f076c0ef80f89f5b1ae41e1870a9f5719143374fa98f72217c4384fa78ea21f041a24fa58c5218fa7d1c6030d9e177431f4fa18eaa21d27cfcf7d0cba21cc7cec69510971d4c4254f7d878a3df27cac3c11f293e6e114822b07653e661ea866b0e413dae37f8f6a9f2f01c407c4f958dfe164c35c870a9f270f6c7b6477990de1de27c8c74f07f93e3e36b8f8d8cf21cca7c5c14103f11ede43787b69f13105420b857c912b226444a80249f0f0bc41894f8589d614127c1c4eb0a513e067aa86989eff197414f4f7d8b2619743864f7b85ea3de614383d107651d6637f83730d720ff4384874f9ea61f4a2aac6ff078e197434a8845108e1d643a7880310da1c342aa8f509eef291407289e09eeb084c10089e09ee7083c10989c89ee3084c5134f6f8dba1eae1fe87d10eb21eac3de82c5072e0d127b6c2f106893dae2c9870a9ed3076c0c881f89ecf180c31f4f658c1e10ba7b1c78b01ff219c3ca40fd81fa004c07f47d98eae1f623dac7570f691ec642687b09ec30b144228f5f90f21eaa7aec13900493d6e0ed81fa9eb308ec1404f578d2a1c347aac8471ea721bc436478390f21e0a3c4c8390f113d462ac84b48eff0e5414f47558eaa1dfa7a7c5e30bb6076c0fc819303221bb27a6c67f0d2d194632883b10af9) (ReplayFast.packedGroup 6 0x37e209807b087d021688d876d1cea021473f84491cde439474280df0c523a1c37891151cd11db688a876c8ecf219c3b3511584f639fa87dc05b036a04bc85450b183a24452854c3410a4642a4134476d9cfe1db413e8d1e8edb39d48588e6300ce39a40428e7f089243ec73786051fda37c43b681c31b5e18fc3148e87011a1e54433875b2253042c041510b8a2e153a7f6c6050dbd1db673a90b11cc639fc04284491cde181473490fb00ce37c40e180df0bc218a4743808d0f2e1e5443488670eda1d6c041910b08220124052842f004a13e428b812d1fda056206fce7501be39fa878c5b10b9142c673f90b104d6347a858ce7f0c5a037e06f80848dbf146436f47c790f21f1c1ce40df8892428473740859cfe037c042827b00f201bc03d8d1f00a601d46d78e631cd238b40de833b2162188c74391251cde00bc044875f105a1e748788e88a24b18ac85050b18216414a042ce7f010a037a83ec53f20fa06a2042c27b04fa39d468f8e6900a6021403b80711cc636bc87d81c50c4a102c8588089056a0af43b0875f1d061f3c41686270fda1e7421b808d04d21484743833521df1a1c2f186ec810b43ec73480531c5a43bc0428e62a1df06f489240859cd238b40de90fb0816014c0398daf021602143b087cf0fda42e430e90ef1d0d187630e84ad20bd449e2f18686a24b02248289123867609a2890c1d3223f00fc04e511d9be239a4742832f06162ab206fc0df2237347c13e8e7ea23306cc6f85109882210ba83fc5d30d0d188683f8dae8647219c3b840df9cfe037c7ed83228bf70cec12745cb88224422191c5cb036218842f781c51cd204440dc81bf1afa38b46f88139222e011436f816f1cde0c8c2fd51178a32146c2fd8e6ea22b14fc1a681a8a21b0c8c28d86d2a12b0b2c1d945cb9cea18842e582671cc643ec02d810301121d6c43390951b5e4434052910a811b08840465113864605b2888c6a90765443e0978186a21704446be46218c423f6c73a4feb8c563fd2340c5df0bc20092310c05b0d023a1c1338e6321b238b416886811d0e016c1338e6321b238b411086210206334408581111b5e35f4052910d011206c40e281bf1cd237c402290d102723fac88587ea9fd7102c21b8feb0a4207c407d81ab05960d241d9510d84421d7c885c82d0f3a0934870c2b501f53fae20584370a423fac07c50d988160d0485c82691fe743643f546819fe609ec73482671cc6016434090fb00b24382340c75d0ec21d7c43487cf105a20f43f6879d0d024182884c049091a10b27f9cff31ce9122e245847d0af9441e044802b1be143860e28088a08343843f24ff3882618a47f940df9cfe410406f42a785960a9c054828e8bf717ec74250419fb6172c73a805b220a18b43148e631d0e43ec82051058bde18fa87fc51d06461b4a87ac32320cf06fc6f8502f814a046c07d40df9cfe3f6c06f4fe784420164046c62320cd022e32286708003022c000808c8d37191434341cb83963f9a340c6250442093415a840b0d01037e73f869b01bd1b7e208902e8d3743fc73a46818c5243d42f1869b0b9e1a0436f50ff80b6102c87d80870eba1d843af875b10d21f3c4168867107a1fb43ce90ff1cc608843129061049a40cc743862921ea1a6c2e7868121dd440e300863ea1ff180487f51018d421c4436640df9cfe3f6c06f50f18442093c30f90f6851b0a341d95047a08e1f7a3b1c2210c460d0412740df9d0239d473f805b21f6021c3af882d0f3a037c19a826904ce398a36fc6871d0509a61108625049d037e02d90fb010e1d843e787ed0816037c71690b90ec63a1a06fc75d10d220f43ad886701be39a43b186df04d11d8e13390f11cc5028e3b180a281bf037c743862120661bc47318e850c0643fe316863e81bf102c31482670a7e398c37682210c4a1a6c2e7864321dd027e0c1800703d6027c06f81011b5d43ee013802f005643ea36fce870c4a0884205875d0ec21d7c43487cf105a20f43f6879d086e093c12686df056a173c32086431d06189c34350fd87ee16e439750fb9be239bc28c90f9882218142175053844206f419d9053011509a61348e62a1e318a487850f78e463a0a87ac40b044218941278437066a148437650f18c4a0884205875d0ec21d7c43487cf105a20f43f6879d086e093429082b521e143ce3f590d9049943c637685e30d361a1c2e786431d0543be741900b8e463a22157c2af2016347c8628e850dea43b613c8e68a0173a04081810b1b5e01c43448e831d120b4c393900b01f943ae1108795049a0ad407e90e987ee439e2dc81f8a12b088484a50e580120064871c60f0a2e10ba870c8670eb6022286ec51902d50abe74080531cde437468f810b1b5e01cc03a80711cc639d486a8e2c854b0abc15283b2a1bf146c191816ea14f08840dd833b0306429c12750dd9cde01bc73a806d1cc601ac7168e8100a6435286dc6ed0c5e11d286cc82d0f39435e2ba8490a1ab111c20486891d063a2486b879f0f9e1fb485c90d4a1af42fc86ac7231d0d434e15880cd08ce1234737802f083d17c600480130be23a042fa82b11cde123406645398a7214d42be42d1820600ac6f88139005e39bc20890bd004e33440858daf014a0094115822921a20ecc0f882d120fd4346157908aa19f1c44866c66f0bc61b32865c7150765)) (q (ReplayFast.packedGroup 6 0x96e113825b03e9027e0018df11cd2027c1328e62813f0214205800321b20b4437a8e870f2e3a1443490c50fbe39bc2fa803921aa108474084f90e823a22001cd1f010a000c22a844f1cde39d4208809f00a6016402b8e631fb238b204fcd1f010a000c22a8e6f0822113c73a809f0a32013421785d10c1e3a1421d853b2259027e68f808500061154737844f1cea027c29e84112269027e68f8df10056110c0428003089e39d4716812f036a0abc290853b1d0e027c0c3877310861e6c85790c91cc50abe0428d1f0006113c73a84551cde1904743865500ea01ec6d78e63055e42fa32ac0851a3e000c2278e7508aa39bc208843c8c8310442e5c63521450abe3ca88670eb6020c15781050c16172c6be44439cd2347c001808508aa39bc22784431ce9188643788108887104404286f50de63a1474390e50a76110a220c0791f810cfe351857d028213da0e5c07b1f81027e1a0833e8007021468f809f0a42000c29d8e870a7a38b43798e6904c6398c85f83410f2a1e6c43388430eb61dcc0dc90c2813f347c04f81cb00b20cfa152c221057a09320e5c1cb088238b404f8d1f010a0a9474386ef1d0a446c0e8834f8a36444a152c1cb000611047168079013e347c31a834d20ce0d3a0e5c003088238b403c809f03a2347c042875d0ebe0a94434882d1cc620f43ef879d0442186c1278335039606ac6f8800d005615047438413010a1b643778e891d0a18848718e6e8c43021420485f5083e173c23386410caa3a0430490aa8bf713fc246c409084111062468e871a3e027c22080850dde3a140dc8089069e00ac2ee85d1221a37c2246cd1f0882000c31a81b9069d11060018413010a1d7c416879d054a398c110861b217e0934743863520163a0c15e8daf00ea1102152c263013f0214734912b1a3e027c02c805700aa398c7168daf059a0a9204fc0030c6a027c68f81c5069f000c2098d1f010a0004044802f005642f47378df10a323fec220848d055d027e68f8085013e016402b80551cc638b46d782cd0ee1027e00180850ebe20b43ce809f225618d4042834f20160cd41aa8e831cc6185c1a9c221049d027e001809f1c590b46110861b0bf5027e3af882d0f3a104c04286f31d0e18d41a78335215e398c03d84408007347c73a805b013e021430c840b05a2148421b87e510ce1d6c3ee87eb105a1e743f388690fbe000c29f87e91d0e1bbc7428e89080a098c7318221049e0cd487a838c800738b468f8e7500b6027c042861908160b4429084370fd620b43ce82631cc6088412681b900050a9e32482a680070ad404286190816347c02d84370fca219c3ad87e710d21f7c00080890206009c00190bd21760d4c0f580d70c411f760d881d5220d0b4673a809f208e38b40e882d11d0e347c02d80850c321bbc74282631cc640cc433875b0fba1fa40df8df10a36153a823c2d11d0e39d404f8d1f00b6436419fc2631cc50b4673a90472016027c858834d07ee074468f805b010a186474182631cc60cfc168907d1b5e01c4833507d8442187415e90f285a3334483e82d0867f027c1318e630442347c02d80850c32102c3b0875f0f9e20b43f6879d086a0cfc12650479cea027c1318e631c5a347c0dc9047013e347c02d80850c32102c00080890206009c017802b217a39bc6f890ff1d0a17cc744810b1b5e43ac05288670fba434c83bce810d1243da823c2211a3e016c042861908161d843af87cf105a1fb43ce8435049a402c19f47e99a3e016c20582d1000202240048353217917c6317869a867f19fc741409f9cd2347c02d80850c32102c31d8281013e148421b87e510ce1d6c19f8e2d00ee411a19fc0850c32102c68f805b086e1fa442187730fca219c3ad87e710d21f7c11381bd000202248618027005e00ac85e8335067e39bc6f883531d0e146483b82db059e1bd47418e851d121a2430790cf1d01027e042863b050239a468f805b013e01dc2f887cf0ec2411e0e282d0917f041404342d180b60b422f8c0850fda17c43b8d12b054b01dc113835520ed027e042863b050239a468f805b1c5a06f404f8001011200bc01590bd1cde37c4823912b0c6e0a941a745f1859a0b3c6d7861d1d050d4e0818d1f010a004c2f890d3055d0d3e04286f50dda1a8474242a5820633441298353069e0a9404286f51d0a3a24350860f0d9a1cdc176409f810a18ec1408d1f00b6102c71687610f9e1fb485c8e870c6e39a40de86f51d0a3a2435086ed0e460cd412a82531d06027c82386891d021d063049100813f347c02d87610f9e1fb40428619081610d43ad88670ee21d7443487411cd238b40de8df1005604bc04f867f03b222fa168c00105a2022289ac079087944ce37a8e84a26315a440fc81f10be20a2897c6ef1d0944b63778e86a0fb01c483e50ff8d42183c87f512b8de63a1a88dcdf10056445e0df80889fb318e47ec5115809a4032833c1d1035604e483350ab8e2219b2823c085089e102c27c8519222e39bc0178421208e02227f5c0791fd5143e287857c9cff018c855476d8c5610fe209843e810b021473f862b08261db421fc06f087d1db63b68e631a3e01640428e7f222a01e403a8e2d1b5e446c3028e6f005e44ac743862302164152895ce7f010a18ac20990a2a237021473f862b0c7d44560428fdb1cfd1db673f80850c56) (ReplayFast.packedGroup 6 0x15240e981d7218a367c6d48db7065e0c2c4bc8cd3028925e6302901490af01bc42b8e88822b074c7318007007a190400181d7218a045430291090a9225e20a2cc3709b205124bcc979013607b40878d711d1925e61978e2b1bc2043c25181458136286a08ad0c50c82000c73181d7065e39ac71781ed1ae23a142258e7a800f074c73480030c82001c0e98d79022a398c6bb8145094635f20a2c979148a25f404a808f028935e67318d7d088a35e40f08dec9c5315e42494d718b7207da2b9c33b0136289a003cd71000e010c20886410006398c0e981d7218a04541978d7d094629144bc8c2b011e37840a2c14503da2d1a0a2c1f70ae605126f0cde11c520c2c7184d779efa35da7bfc5b303ed3df60f08de099a333445224f7b8a3a3d92731c06f1fa535c66b881d31cc53dae0378856828b07d40fb83a7075215d40a28fd69d1b279426289ea90d30fbc0fa400784fa1904001886900de01b40038e749d1336c40eb90c51b521bd46db4e859cee3a346f984a306162c8a717ce2f089638aa003c1d71cd6074c0d88e850816112c0308e2f1afe39946f9833b025e07b405080310442060c85280069d0f07b471748698006026c4348431089639d40e981d7218a128c08a8df31cd60cbc746830b143521a67e98d7b03a621a2742ce771cd6431473dc6f51cf5389e0f68e269d0707b4714487988d2408a320c06b10f200340e781a703560fbc3208f5a9cdb36b42228daa9c5b38b473b84511cd903a602f80e90ed21e641a982690c3639da740c61b049939e63188fc29cd739ac2258e669ceb36c42258dac9ce336c42288daa8ee31dc47f982689cdf11a48094e2d88961114738486790ce1dc26dac3ef1b5f16cc7ad487980d6000c43c8d1f0136048c1758db51be2128c2658e2d0b6236bc734cd711cc707846cf4e2d95b2083c6384df195a6083c6354db59fa615442d88d7d1b5f04e484181ab07de3d6a6bec8691af5347e03581cf013933466698cd0822b043c08a8d7099a7128c2508db499a336b473c810f094a291243cc27d00d63f4c00181cf013a048c437844b088a39c42a78d7f0a3207846f9486f800639dc2288e6d0a9e35ec28c886983c237ba42ac0eb10aa0932433c7ed086a093242fcacd040229f242bc62b1f85037606e8742867f3e2419f485380ae4152426c61b214d210e37f900490831bfc7cf425b83b6096a41fc067215120f61e3909a9073089c7e54837878e3dfa04fc411013d20b608d90d090571044863482980ce4362413c0672245087e10f8ff6904b1bfc80145598ab211d2387c6ff0e1d08ce10f8232846f087c11b481f86ca3e4a128c22104a109261108248886f102c21b424d84420932125c2210495205e37f8f7c8fb71bfc7d6470b8dfe1c2a21cc40b08711c3637f870c8f8b1f6c3e247818fb61e02408c839106d202e41c88168fff20e440547cf90721ffa3a5c7cf0e951d863e787608e9320b43a447eb905a1faa3fec84d0ff91fd642687f4826f217c09b47f390be1fca3dcc85f0f711a7e437869e8ed721bc3b5474590de1d12051c86f01451fe643787f88f9321e43e447bd90f21ef23f4c84310ad1d9643487648e7f219c39f469f90a61a7a2e7c8410b9d1f9e41f85ce8ad320a42b447cb905615a23e4c8250ad11dae4138568873b1f2c1ce47458f920e7209bc76b026d001e3a280068e7f1cfc00347498e92001a3a5c74b000d1f96388860921991f7e2f1866e8fbb189403384a320bd1e7e31890ac8c3b018430e426980ce09a21afc41306bd0cce20983328f2b08948484773882e413a3b8c06720c11d7e2d8909c8e8310447fd46a380f23f7232ac4111ff113de03c8ff4828b07740a2428f84520a3a232c41508c9090611282408857104421542fb84560bea21ec41709ed07de0ed81f683eb076c0fa442f87923daa216c411085910a62088428854f08a4153441f87e240221a7c4111fc5061e2cf8f98813f120c2164003800639d404f8067085e398a042c18b0049000e001808500d63f72042c003010a01b4716841f00ca3f2473a40859c5a398c32a800300c6027c042824f03ae3a1c0c386ef1d0a06cc1a78df0830f000c031809f049e3a1c1a081d7010a42bc3cd88430ee610f40c3812d025e37c401f90df225d10f6001806f0826148421e46559c5a398c734808500c6027c001824f225513f600d80c8883f000c13c841e888701bc210c6311fa1107e0428003013e093c74386f31cd1093e209853b06bd027e042863d013e093c734409f888605d404f80851cea18640018cd30dea1bcc1b78e8509fa4314737842f1cc61084134841f1be1110e04f8e2d08864462320c5b30aa10fb61f68f7a89fb000c04285f30bea3a148628e6e813f027c221c003084243b221ac7cf0f3d108604286f50de63a147438e890a361d0483b409f849e027a07cc11f01f10abe05480fa849f09e400141fb815603ea04fce69010a39d4001809f088e39bc8629132813f39a46f880851cea18640018cd3013e38b40e782af1cde17d42178e6304421bcc743841f049e0cd40fd441f8072102c3cb879f10d21f3c3ef87ed083d07ee744853f0006073c0358cd1035206ac00683f70e4a07ec08f809c883f107c2108437086a13f427d85a908be15a440f85288877002c07d442f84ca000a157c003218a447204fc09f1ce9))) (q (q (ReplayFast.packedGroup 6 0x1ff43e54553805e00ac77e8fed1c4110ee1848de083e700d46b38087010606f40e18e551c423fac7f68f1b08923bf2089cfeb1e3503ae7a180351ace36c42a98d99005209c413d82671d223b54756861f022607cc6ed80a1020a0af412687990f3a1da485b80eb010612b40de8d7d1e3507ce0f98db31e3507ce01a8d67005236c422684491e5e3bf409086051fda388418381c31afe020c3ae875b1fc203fc11b824d0ede17f415a8e551e8a01c428b843b2211044e7a182671d5a09ec76a80351ace154c6cc80291b62044c7978da31bb604840888f430c3e00d46b3808720a61d6c72a80ff049a0ad407e81f303e21cca6d1c61f005204146d141139e86099c756861f006a359c2a98d990052369c0898db69bc317f411b48798bfe21e2089c029022612848214db985ea0d6a6dbcf1b1bb636ce31583329b6300d46b3805902b3099c75640b1816205622a9c27b1daa36a47a182671d5a187c01a8d6700b209c4748827b1daa154c126876f056a0af472a8db11bb5154e01a8d67005a1e7485b80890106154c6d98f1a8aa700d46b385530892012477e4db3806a359c31583330216376a6d8c071205d08ce7f482329b5300d40e28d6690cf0ad44334da78c3e01640868da3857a021c6cfd051049935fe01a81111acd35f67f58e548bf717ec7a24d79806a359c2248cd3a1423bf22a9c0351ace1134224855290af00d40dc8d668fc31a8c78d478d83c2388201cc039060e08da3b7c06306760d4a2b9c4831e5d154e7978efd0c0a027a01ac0351afd0b463458f3a83af10147a44061846e3a4201ac0611c4200d409181d383c2366201ac2791daa074c01a8ddb00be0184710827d04de3cec748861b202217dc01b878b0f2203fc3f08cd305a20d4c77e8e5506de123481181cf1e9213e44e4855309aa171c79741d3806a376c02f80611c4209e476a81d71dfa00e41378e910bfe0c1c11b878b01fe09f479d861b05a2111c1268e551e360af427b86311e85018601a8ddb007e074c0308f1b00de4484094812304fa099413c826f1e5e366479d8ead1daa3a4402f85f700661dbc2288efd1ef614647a28309201a08dc2b98e548edf018478d806f04f23b5413e8f3b224204a4797868b1e8639e429e8e5503761dba030cd7f0c4a00d46ed885702523cbc25181231b32018413e827904de3cec76a8e91089617dc019878c90af074c01f82651d5a448413c806b04fa09bc76a835d1caa3cec74888270bee1e5c7f088570896111c7978efd1ef614647a2842b0612120c11b80331b31215e19d81bb15711efe1338f3a8f1f1a2c7a1476f82ea099413c809b1d5a0d7476a833b157100d608f806904fa099413c8f3b1d5a3b546cf81d71dfa00d42238f1b224238847e986a30a4239fc72a403583ae3bf41378e9104fa3cec42b8d99006617dc13c8ed5023e00d43df803f1af23cba2b9cf6305a1075e13c8ed504fa334c79d40b18ede1e3a01ac03504fa3cea01acd7d0812215c2fa8d99006a074c0eb81cf1c423b5472a812f04ca3ab41ae822100c60b443cb881b0e86408c05885729b3f186c6bfc2651d5935f608f8d7b80d202726bcce2120221e443f08d77a046119c2738cd18b8e3d2242bccd110ae3cba669d0c50dea3d12668c12910df3d24434c5c709c9215e034868b1e862136169902e8f7f010401f803d1d2238846cc80070fc61d3480882791da915be3458f2e89371efc1a24495892a15bc24d40e981fe2134134801b01d12136312806701fe4384126451585ae18cc7e3450f8a2a143a0c1c12f036e060a414c6371fe11dc63d2839c8c83176c33640a78c9a029c147435f87e20eca1a4c5990e310c2e1a481aa828b0fdc08ac5b91eb5043e2cb849081d30cd40d5400584ca0012003c0351cdd001613e80e91b62190400280070006368c6d3810f1b5a09e46d481bb04f236a44148db9022a334c3178145099e272212dc51922110516170869b0d1a36ca087c35f1b721bcc13c8da881d3398c00280070c82000c13c810f028a215c081812301d2128c73384cb03762b647bf8a7281d303a40fa83ef15a632540bc8c5081d329cc5a5817901d206ec72f40e98ee203a40508d7a821f38ac251810f148a0bac6f840058006001412d8da700da3f041358e7484b719040028da30006001c12d8f6b1cda3fb46cf90c51b6e36b4312827f1b520cbc0db830b1cfe10cc558425b9cea36c4738835f218a36e43778db6800b0994002405d80861814216400584fa398c001805d04f2001202ece6108963992002c0031cc639ac3208e2f000e0cec002810f1cd638bc0dd81ed138a21a44de40058006398c73586411c5e0cec02e80070206048c0f6825b01d20014050884d1afd096e00184a310dd01960f68a6e800f096c7318641000e09946d18da7000636b40e98d9f03ae36a4032827d1b61019603282d10dea04543cb8db7103643146d580390982404a12dce63000e190412d809b03ae000c135885790ae38ac7338e61021e07b419d89e110d2289a12dc00303a6075c12d809b10ae000a12dce2b1cee37bc733805d025e043c0f6884d1cc201b404d89e104b618cc66841459d06389c19d814490af043c81f41459d0e389c30d805f06a61e743f587dd03da38aa08ac33b0ee1001e00180071cc609f47164007800e00f4001811510ae39d46d686052212) (ReplayFast.packedGroup 6 0x376c02a912901be3ab427b8f3b0c3612ac71080351ace04c476a8ddb00aa03ac33c8cff0eba1d6c7f080ff20223a041a98e91056a0adc15d833705da0aac6cc81e71f3a0e7227bce21006a359c0988ed50056376c0f9875d0eb63f8407f84f7056a044a0f9c0351ace015408581f28227037c75680351ace376c02a8112895712ac79d80351ace388401580df1d5a04c476a8ddb00aa070c08680830eb603fc3ae8fe109ee0ad4089c24d04920cec72a862502251da63ee811289ef0bb41388291046a3a42255c0351ace388401580df1d5a04c476a8ddb00aa070c08680830eb603fc3ae8fe10c36404474083531d220ad4176836906da08e450a413182623882254c6a51bb504c601a8d671bb6042c13d8f3b01be3ab430d80351ace0d8c01582211bb601543b480870eb603fc1918e8106a60aec09884f71e3504ce30984a8826300ac02a80870eb640843ae840b208610dc25580e10e8604bc0998131068a1e3e7d8852889ef03ac01a8d670c6213dc8568e550a4204bc0da90b48ed300d46b3802b00aa03ac2278f1b0c6213dc8568e550a4204bc0da80830eb60c8c85a4761a02a03aa352c0350216359a345c5fd061a020c82482368c3b16dc7ad45fb876614de35282fa8a3b14740b840398a3600e4748451b8bde184c30885fb1df9121640e852485a3012421542cf8c9a0a3a06fc7bf01d618cc6ed80351ace0b3c168844f01be3c6a168c0351ace015412e8e91005a1d82167c2cf04ba3a42167c0eb059e00d46b386330bee00b43ae8fe1046e0bf41318ed508763d14808826d9c42086607586870a3604762f185d30da503ae29b8ead01d604746ed40eb81d63cec7a1868b090a3cba08ec26d1caa0b4408e8d991e8600d46b386390eb6408430e82188c7300a402a88be8adf097475645379e8603ac79d868b1e5e0b4408e8d99006a359c02c8da3090a376a10cc2191e3509b616880351ace04746cc802900ae09b486045118a2e4422136c0eb1e7609b43c78f2e895b145c254c04f221109b63ad902101fe00d46b3805705a204746cc8f43090a376c30e8da31e363ab41368fc8890b048443742d181d63cec2428e5509523a442fb82d0895300d46b384851caa015c08e8d9901d63cec22b8f2f089e3c6c22a8efd1afe00a467e8613069e013c23b847f221204b428c8e21036a020c7e9875b01fe09b2242c0eb1e7600d46b3844f0fc10b4608e8d99006a359c6bf802900ae0b44220c1b901050b4601a8d6701d63cec22a8efd089e3c6c22b8f2f023a36640148cfd0eba1d6c7f080ff046e09b41688441025a11dc7e885d10bb64172220c47f0a2210a43a0860f1c420c347a2426d81d63cec7a1807b00ea09b2168c0351ace03ac79d844f1fa63c6a136cead05a2376a096c5370a6215f208ec0eb1e7600d46b3811d08ae113c22a8f2f1e363bf402484830f320d3c21585ef0ba2183c74884f90a3213dc7a2802d1c42395418681b5025e02c60588236823b00d46b3811d00aa376c02c8ead00a60b34817411d825a03ac79d811d1d2217dc2428f43006a359c044875d0eb6206c7f080ff043e08dc148868b1e5e3d24093826d1d5a098c76a8307087638847a280451ef6171c77e84e708ce408a136cf4301d63cec30b8e8106a60ad41b482ed080a3b5210cc53d088104b610c8f1b006a359c0dc86a31ca9047624280351ace15bc710811d1bb601540968089038606161368ed4825b04742568dda823b15bc7108047044a121410c8f1b082603ac79d80351ace029403a8025025a047483581eb0c721da4044875b01fe0c8c25485210336061472a4769806a359c02b80591caa3ab40cd8fc08c7300d40df8d66823b3d0c075811d1e7515be7a180eb1e761da46ed8639023b04742b74639806a359c02382191e36104c11287691bb601d405280250272395402b84850fc6021c3ad832301fe04b40758f3b20d603ec25481eb056a14840c28e81037a3ab412f8ed4895301d407d8fc3056a18e425447e3808e104c1128075014a009409d8cfd020641ac07d83f3105a42523b4c0351ace015424284ad0ec3042c04344ad806a359c02a80eb1e763d0c3ad80ff04ba3ab4168c2bd1d0108667a180eb1e76185c01a8d670432040c25682d1208512b625684a11bb6047479742198432009c0248047008a3bf47488e21006a359c02d8761216e445a3b0c0eb1e763d242fa879d0f2200e410f8ed5052210141768263056a12a67408eac843300d46b38f4301d63cec30b82191bb612b4242810b208512167a180eb1e760b466db856e843300d46b382d11e5e0864017876084333d0c01a8d6700b603ac79d86170432417c25484a7086e0b4479780af19fe121471081bf01121d7440d87690ec33bf4241906e890b3d0c0758f3b0c2e00d46b3805b043210dc290905f0952129c1688f2f015e33fc242851b1ef63bf43b487e30ec202240d88cd10a991da62fa8768890b0b442428f2e8fdb14643a0448581d63cec7a286f51e923b5441685c7080a138c39e84850e4108661688f2f014a00d46b3805b0fda1d846db8087011207140dc81bf0432086c76a8e551c4201c409c8f490b8e10144b5896f004936de01a8d67005a00bc7488efd0c261e62168cf4301d60b426d9c26d1b523b526d3c6050f3135f60268f7a8f33012404f4769891a408c2c484eb08e2)) (q (ReplayFast.packedGroup 6 0x3b520ebc0eb0002189c88241d581d6001c0308f1b0002189c6bc41d39d2203ac0008607202900d600080350aa6359a0d2c0711eb90616312824c8113037c01a8d671b5202220c1c139039a06aa06fcdb1000303ac01a8d670002014c02b805900b639547568f1b0c663fd2000c00701d600040308f1a800300d46b380df004e00bc01580291dfa38846cc818303aa000474881830a320c840b6418380023a443098f3b1daa1bd47a2832705560902074c0730a29037e0008e910ade3cec01a8d67089e000474880df0eb603a407f8827030903a679d8619006a359c22780011d22037c3ad9021086e148472a80e9030a03fc7568269066a001c0388f3b00023a440758cfd0dea3d1442686111b32060c0d781f103c23884025832704820a8c15485fa830704e43c640e9800e01c407480eb0a2a0b5c0c18e21034a006c0cc8100834b000474880351ace3cec227800700e208940f08d99008e02940808025032223420c1c0011d223cec12f8ed50dea3d14075800705ae18cc193821881d300046d98e9081bf00d46b38db30111000679d800701aa03ac33c80351ace33fc01681a51e36016c227800100e63ab406f80e90111037e2fb802d0eba1d6c7f080ff043e08dc74083bf050a037a074c00700e2215c72a4001806a359c79d81a51e36113c30c805b005a001c0e98d9903ae3ab40c1878b0f2203fc81090b704d210dc00080870a4206c40bc810301d239520ebc0351ace113c00380eb0c660b5c1318ed503ae071400041d7806a359c2fb802d0eba3f8411b843b20220bf41368f4483a7001c42680ea834b03ac03080068003044400041839e7600d46b3802d043e0a4c14a85f7046e03ac00380d50cf233fc02c80df0f3a42dc82d40df8c360164740835305e20f8405fc2c50f620e72032c5b10e5d018603a842080731d4c3e5400780ca001c0ea8065017e00d46b38ddb00aa00e477e802f0952021c3ad80ff01be3ab40c18353066a069479d85f500c2075c1c6406180ca02fc01a8d671bb6015401c8efd005e12a4043875d1fc2001c17e832100c1069613d806483130bf411b418380ca037c756861b04f63cea032c0bf006a359c6ed805500723bf401784a9010e1d6c07f80df1d5a019419a835d06a609a40c1406583a601940c481a51eb616e40d24189800e0734032ced5017e00d46b38ddb00aa00e477e802f0952021c3ad832301fe037c7568e55104e0cec8298f1b0c2a062476a80df1d5a395419d80351ace06f40e98ddb03ea01920c4c1b103da062429090ac83a703ac3948f48834b001c09c80bf006a359c6ed805500723bf401784a9010e1d6c81080df1d5a06940d480790a423c6c3128436817f376c01a8d67021603ac01a8d6700723bf422a8f3b0c4e112478d90ad0a423fac72a80df1d5a376c02a80bf0eb60c8c0dc81ed03120cec13d8ed4817f00e477e80351ace112478d84551e763fac72a802f1bb601542204039800e037c75680351ace376c02a8cff007236647f685191e7602fc748802d02621a9404384570ae61d02098c5f7005a186c02a875d0eb63f8407f821f046e3a041a982f1077e0adc15d81138f8e1e8414f40bf800e013428c8613221100e601c8f3b000e01347bd8f450be6037c756861b006a359c6ed805501d6146488485d10ba6184c74880bf0f2e419412640bf806a359c0148fe1087608dc76a82fd03aa05b2053c5dd224d00e67f6800781be3ab401a8d671bb60154710802b02623b540e180390206020c06e8e5509ee376c01a8d6700aa037c7568e21005604c476a81c30072040c04180dd1caa1d6c81080071e7602fc77e80a71e5e114c3b440bf800e3cec3028760800f04c476a80351ace376c02a8e210056070c01c810301061d747f090111d22001c2558efc800f388401c80071e5e029e09381d2800f04c476a80351ace388401580df1d5a376c02a81c30072040c04184550bea3d243ae881b091a13fc7a2875b01fe3f848088e910a36093415a80eb19fa001c05f8d99008e029c12081f3064a415a01cce21006a359c0988ed50386037c0158ddb00aa044c0f382331e5e0434041875d1036144479d8281095a3bf400380391b31144601a8d67005601540e1810d01061d747f080eb0c4e09c47488307220a08da27bc6250307186c78d8feb1e7503763ad832301fe1d74110876f067604bc2e6824901ba060a256c0351ace388401581311daa376c02a81c304663cbc08680830eba3f848088e910957184c02784aa846700d46b38ddb0216388401a8d6702623b540e1802b1bb60154041875d103608cc74884ad1dfa13dc1388f3a89ef00d46b3802b08aa17d46bb44ad8c26013c1388f3b09571bd42888f4484671d747f080351ace00ac0758307202208dc79d85ff0c4e334a01cc75d1fc2206c01a8d67005608cc2f786070072115479d4233808e1d740758cfd04820f2c16f8271014e3cec0f98f4907fe0eca0f9cfe1103600d46b3802b08aa17d401c848d048213fc18d8f4483cf0b9408940bf806a359c710802b02623b546ed805503860434041875d0eca0a441558d99014202fc2338469069e3bf2089ce2103ce00d46b381311daa00ac6ed84ab1e7607cc3ae875b04e23f8407f8e9102260c1c15a8232895717bc2fa85f70be63bf474884ad1e89079e71080351ace04c476a81c30056) (ReplayFast.packedGroup 6 0x6d48874f1b8bc2176431f4efd8b3a0f4c80744fb8c9615f20d0c19b03420092193c32709f53b56208841509213ab62c186d49d231b0436385ec9d1b0fbc2db81a303f13a1e2ee85d10da53a061f7819103e937862588d2b8ea62082668c5b7032607e2150c3ef033e07d214ec2a107220a7240cc2150fcb080c4ef4619842a22422b9cee91aa21124782456f888a114c69541f38c3207cc2b7451b8b161af4387903b1f0907ce30c857303e6146a308c3b9168913ee308824083e718642b98cd1103208045ce81f30afe165c634859918e6165463686610dfe02f41e28e8d10d621cc43a87fd0eaa07a463585ad08be1f2427d847283e71f941008b9d0b220f142a4854718da31bc27585ab03e631cc37f86610d6e1c3c6f0886a83e72e7405e859108ce197c2d88735109a3a1c25d8c1f18d60a5422f81f28fcb08047408c6909be1f944268c728fcb080474084df0a8e31bc2d58b9d078a1bfc2c98e8d10d621c443988130f4a152463684eb0d6e1f24282850108ba16c40a381e102ae10642e48c1f092219743f2832f045a0a82746c2010a9210dc6364e8989d61f22733c6eb1ccd3a1e1e9871f0e3a182433886c10bb61914398872d07e21bb2742c3f50e613a0e1dc83fc90330e2430c857319a22062426c5990b621cd42e448198402307c5ce854718de20642a48c6c90330efc1b1858d02ae1aec275850510321d5c18982f110993a060ff8201146939ee35c86bb193539c61f587391cd92d3e2cc8b4e907b16143ed47bf850a20f230cc57305d618643df49f78996291230cc2eb0c3215cc66889f708ea19e43f18e71078a19740ff881710e61e9416f8841140e12ec5a28b47017a165c52147e38e720f3c2cc871d1cea1f8a73bc6731e8d39d61e7873b01bd39c60ff8a4c8f432d141628f5f0f4139be1e7871e93ef07fc4fb4e6d87960e1c2034e6b850a197c05e829e9cd30a1407282c49c5738ac4384e67832e0d6a188c7b9062139961f58737080d398639b871c9bdf039410fc2c5043e12d25a7c73b0e3d2d2e2c7870c91a30a1408946a58d4e10f230cc5730c321a9466881fd11a12b461e5840691a32a2446688d10ab21ce42d88adb0b26197440b88730f4a1ff45a585c915a612ec26f8ad1017a1b525a5c3c50b2e2b4405e8b4505c62a6a5a4c85d085d2d1e39c90f0966f1f1c3d0829a8c3307f430c46a583fa1a92597c1ef0f131e243d94b0d965e29ce7d081e891f311c42af85bc8ae715cc59b82df05d62c344f08cd115fa23e45a788fd8cba0f1c40b80b510e61e945a248f98ae629cc5a68b3711f223f42ac4a738ae62cdc1e7873707d6101c1c58573166e29cc10d82eb13c12d16142829e8ae715cc7ba4b2f8cc2163c38748258b1e20922b9c573165d1b5622f84708ae7334457e83b91bde165c5a280bd0afe16645a7882510ea1d540f4814710e21d4443588090b2a2d242b985470b8a2d2c36a8e610b522d1a6f7cdef0ae6334457e83b90e6a2d3c2a4854716922d2c27586b70b161104438887310261e9428281e1106e0a141708b0c9cc313ac72a852906c605d472fc09b03b1395635b86f89bdf334457e90f1168e12ec26f8b45017a164422f865f08e21fe442385b11bde1a52718c5af0b9138be30486d30bc619c2716c5b10e6538ae40985049c4f15245a44e218dba0d126f8c1750a51096612c90848fcf1d243f34cd199a20b9c7ba4b2f842e2d3236ac6d70dba1b545974def8cf219fc39883f51619334666882e5166d37b6408886290cb16641ea85b10e6a0fc438f872f0e6219944324de18f92117c6354ddb85ea0cb26dbc60b221136ce36e881e9b633e443854da98626368e3ab88189b3309541ab4d7f85e21af43f04cd18402334210cc6b70b161be410c870a9af30ff43a7870c9aef166438e4d6783ce11aa67fc45f08d5334e2d581810dba3e0a668c2e503fe40b245fc2f10fc30f0c3f0486f89823d32432c62f02e5202e40588628f031e0440c48578fb22192426c383188520b62d680e503dd1f8e2a3847507d616c4397862f1fbd1f8618987b910e21c2a3dfc20303fe292a3dac84b0d2d1e3622f84b48ed30594196476589aa210a3b0c6b70d7230b2352c1ff139118661018ad88bf721d440885bc8be7162c3ed456f8ade15ce107820114e515be56181fd166d154e2d98f688a37080c1008c708a2b197440b90990535097e1f9825e8a2318d485644f78b5a06042198fcd03dd12b62ed863e89573ea418944a99ea61f6a220c58b0d6e1c2a21bc6b7085d0e7686d862f224d0ce61f58406864b204c28041f1817a07c2190c50d0af90b5e219852c85531ffc25a42a385e21f1a0f8c41b052a07c42374295877e162405e826d82ae07a212fc0f11b5d08ce23881f103d1087e3da880c84331d4443841f388e207c63fe877c824b364c0928d5c83cf1f3c43a41d790e207563a886fc83a711942be415990e61ff423840eb80f23f4a06fc3e70702101a01ac9cd138203944de40078c06181477d400181d6001c00080611e3600d43128158806b00d472a808981d6001c0308f1b0002099c13d80891d5a3b543ad80ff104d00d60eb81d3006a03ac00380611e36037c00080d50cf233fc03880890eba1d6c7f080ff046a08dc1df826704f621347568ed51b3209a412682ff05260ce405f408983aa00d4000827b0112)))) (q (q (q (ReplayFast.packedGroup 6 0x98e04180570362096e7e48cc680fb01040298091196e06e4041875b064601ec0ba80d500fa335c0238ce50012330405082e101ce0af467c8631215a1a1c29085d3216a04bc12d8cc684c3040c0248107198101ee79d804719ca0104029800719e201cc03d806d00ee33146758cb7199a113c67a8da71fda43946608cc719f600a408281b504c21a2c66a404783b607cc020800900320eac1d78047196e11542248cf519d618ac13a807904f63d9c66e835719f61bc431f8cfd0baa1e4a044c62310a5011e020806f19d6111c13e8cf48083011c67a808919820aac67280411e7611547a4404184c63ebc1558ce504c60224660804719ea0ec40ee83a503be3cec223845519d632dc2098421004a01041598cc5044e335c1d883ab19f20b6415e888b016a2472155c2ab196e09e466e804719ea431437a8cfa8557098c1558faf19890aae0ef81dd08220aac012822719ae098c0448cc1008e33d41d883ab01aa041444a844f19d6108467c82d9057a222a155c04d198e02240f08cc084c70224660804719ea001c67881db025232dc0f9844f08aa33ac6728ce3009a3d0a12ec60f1f2102260038cf1024e011c67a800719e2076c0248ce5011200f465b845503e502260238cf5000e33c40448ceb084233e430b8413009233942fa81dd03be1a040648275004a0ccc1488cd7044a331466a805f057a00ec15542359ec608d2044c04719ea076c12e81f280930124044425d800e33c42278447196e339401e8089890641b2023c00719e2076c7ed827d19d632dc023827d196e3f6c675805b03b633041338cd70c4a09747d78cc5011204147bb873e84bb099c66b800719e23f6c67581db024202240f941318892417a07cc04501910226662808904fa32da044c067198207740ef8cbd089204146728fed04f63f94302808799aa331c1d283af19ba0ca40e180830eba1d6c7f080ff0876023467d8cfd0d42145c36940479b4e339422481f2800f076c0f98263198a001c67584a3010e03e40238cd5074a0ebc0ed844b19ea43147f68cfb0662331c1868b23127e07b47d6806b1999001e07c800719820124043806f19c5021e0038cc101f201242088263198a011c66a8cb3196e00b4086805504ba09d466b8089010e04c48928cf484eb07740ef822700f6009207cc04719aa33942ff803b097615c42bd849104c633140038cc103be03e40818123196e114c02a808704ea1d74148881b1fc203442468237008a055c66340f9897615c42bd849119ca098c662804719aa001c66080f920da0a4401e8cb7021a114c02a82758bfe00ec825823484c7098c13a42ab9f3a08d213ac0071982046c7d7807319ae001c660811b03b609d416980fc84eb33ac3128067000e330408d8faf00d232dc22681db19f2128443380fc84c7001c66084bb023603e40ef81db00ea0b6c07b425d996e076c675844d03e503e62bd857103be033c06480490921037615580c8808f3cec07c8cd7008e014c12e8cb7089a115c229885519d633d46728ccd00ea3fb46628cc7021a00ac13a805701ba337212ec04700de33ac225827719e9011e0038cc1008e08940ee81df1fca097401240f983ba077c79d80f9196e01b40208fe504bb104c672844519d503e679d81dd03be11342298ceb19ca01ec7f240079e76001c044c089196d001e0038cc503be076c03480f8808307740ef8040800f001c65b825d094a128c67c844319d509760038cb7097615ec2b880af092e09740378ceb04c633940378ceb03b607cc02e844b19e9098e2348445192109760038cb7097615ec2b880af092e07740ef826319ca11a44c6825c84c702bc1d881dd074a077c7d68fe5131a0acc05e892484bb26447a28024800f098c66e800700520774044825d04ce18e466a8cf50eba17dc40d8fe1046e21e421d901105fa339467d8cc7009a1472131c263000f022431c9051000d0226226845708a633ac67a912519c9001e050810900aa335c0bd8cf90ece333411080290c721d7440d8fe101120d4c85785cd19ea1d0c097827b198e3374003827119a9001e25d857b0ae202bc24b887908763394003804d085902261a080890e4634023b3ccd700aa215431c875b20421f746758d9f01fe0d4c19a87669b3f188c2a08cfc90ab113422b8ceb1fd633d23b3c75b204207740ed87dd19d601e429e81ae8e7f367c31c417b857a187c252885481cf08843b380ff049a092407385cd02f61cfa7fac54721593fc67f88b3b03fa2b1a7f8c20f040229da7f4c00902013f2e1018b389033076c7e581db10313f8e0fe89ea9fbb164c1e4870c9fb3231c0fe88f29faf1e943eb4fcd875615dc3984fcb842e08044f54fc983ba437273fc6251cfd3f160fe887a9f83076c442820111253ec610089d69033206451f4f758c16010c7ba4cdf8896114466f451b82a2146a7d6c1dd03be1044021802499c71a047e84cbf888a338a020c2250082009265ec1dd03be32f47f28cbe9f5318a43994cbf805200bc65f4fa1974e080c57d4f9f9f8a19ba256c601095a19c27cecf63049932f6016802919790c9e02583269f33189c8814f93817a27ba7c8c51708513df63cb83529ef7176c3384f75890210b2488c911040225aa340c1dd03be1a027aed04901053d2665b8f45807e3d0e0f08cc69e77076c0f9405780ae06d40414f2f80ae) (ReplayFast.packedGroup 6 0x1d14182829a969f2d3c653865f17812d3e32d8b4e861b0f54186506d87aa0eca243c2530706121a835c4610081419e2cd84e5092d419600e801701ed418e36e86f89f930fdc0ed8f9b1f921c7a830c01b002a03ea7e4c6651f91417e2cd857d08fa147a151c3e105451dc682f8771184d417e1b9836918991f8679486f51e69054635e858b02a21f823bdc1570ef540367cd900c9e870fc47a1431382ae1aec189477186da306a180c30706021dc414c477d877e1df282ec2d305d9416e1d98f9f85aa0b3a3bec7770efa1f1c3d2839705fe0a62662c0d321fa054e7a78040829305240a9874a8f9b1f3443b87088c1318247cf42c7998a21ca161c2c7072a0b0a82bc18b05f51dee3bd8312a0ab164c3f05053803a003c0655051870e18e23c9c6830f250a7e1dc829ea09f00240b5404b865a012c195504b803e00440644cfd847633f2823c3d30d9216743905033a0660512821c34d0f2940fe2cd84990af2147a819c2d301a53dde8198cc11eed40ce6608c4c8aaf155c294502f8c0e180c197502d8bc6176c37650238c1219ba11fc23f065d40861e3865d106e406e84c8708a02716d4399460d8c1a19ba808c19f03320092277c59b09dd403e00480fa859f02a4167500d8b3e3ff43318fc899bb05d466e48299052027234fc2430d3d402e7a98440a01321ac2204d9987de36623aec2f50eb9378649f83b28fcf05846f04245848e09143f34ce78532051c67350058b523ef440484b50ac614a27a4c2f51e9114262c6814f0a11400e33f85549ff71bb43ca4ff98b361242194c32905313fde05a8bc09fcb16e47c44fa98c4e3ea2194c22d06513f2687e80d30b7218bc71040238022008c0b54fc187d2101a334c3d10d8e19a438d4faf888e35127d6c2f506ad20a603588289f3b07e40388f5a9f3300f404e4329828e0ca27c8c43d0af93de603581aa9eef0dbc5664d99833e36627a4c1a306b53d167468aee80e716e41fb80728e170ef43854f438dd61cca79dc2f507de3ab61d985b91999399e0b2832e9ccb18f437e4df18dae37c2710cf8902e5378611d832e9b3f1abc11e4d7d87520aca680c0d5057d33f60b0832899f719e467cc6d70f2933d60e881f899e318f434c4cef883611ba675c45f08660aea673c22d065d02160c7808499cb1974142829a822b0fdc06a811499c70bbc3e34ce18cfe32020eec1dd05ee3de21a3c2bf072e0d1a65bc0f5196d08f611e8161065d337e39e90fc8a9b14fc2a640b9904a079c05c47c58f8a21da66ec0d51ae1335e7ad80a510f133562dc8f68999b3d6c0548878998f1b341974cc5816e1ff42614cc186ee0db455f40b98b1e198405c4cbf87ba0f7c58b4cbd88c621e2039c83900e6045265dc5d120fd0eb61b68b32849703fc12543a3875a0e8c1954cb781e6009265ac1f91f1606aa659c84b0fad2d3e32e8bb296970bdc01247b58f6a1f5a4c6c3f502291d9e3748766927f1184231828e924b0f741ed8bde923b0be41d948958baa1744376488b87663e6c14585ec90f307e47ad886780e203ea42ac01b0355214e7b18236905301a46b8481b81520a3a40cd0fd0082034a3eec6790f2b16e41fb87328f271a142f647678dca17b205cc0b90987130c36a475d87de0eca3adc1751c411d662bc84908e7f196c5a5469f8cf20b02345c7cf0f4d13de1f184f68a2b0f2428a44a5891a12920bdc05f02f50ac62d18f8283c717f4158407b83c601ea098c05b02611a061f88e668a370f0c28d4057897e3ab2015c02b00ad0c2e09f830a8cd71c0434f40e7824e039a03ec5bb00f9061603381848c730f3c73246178a7e20a22e5c4130b9517d61f48dae863b0ef43ac413b863a04ea2e6c3cf169d14760278794894b16e406990fd1ed218bc376448d87d233420d6c5b1035912260f983f708d1121e0c883ef06ad11a67ad81f288430ef422043b187ee07ca191c5dd0ee50c363358ffc85b311ec244857c857716a427582b79bc2149a09dc13b0a6d00c603a803085630c3411b42ab80123f4213ad0e51fa1096e79d825b0c7a32d212dc25b1f32001a131c071035d0986038810084b7001c300857707563ea431f41e5840231e2043c0871f81078e66f8ce7088e338209ac01920c504160ab814f1385039e1588487019d02c60268fc8813f042c0888cba80f701ec67740938402080c4b7408783b6021a048c8f7042e2452043c1ff042623da03ec215103101ee65f8ce8808f41c480d40418c5e1a1a018c1211f5d001e0038cf1008200240238ce51e7600c4662807500d201c46758cb7199a113c67a8da70c0a3fb48728cc12212331c67d8271005213e409781b519aa01262fe830d016100c603d8cd71e76011c672804100a6001c6788031199a01ac03c8cb719d6113c67a8da70c0a3fb46608029020a09c413d80868063011c67280410012001c678807d006232dc016802919aa3304309809e80630104048804100fa011c6728009000e33c40248cc1012600c412d407d808e33940038cf104c201ec66b8221008e33940208053000e33c465983a50ae2076c03e8049198202840f6888303c607840f28cc71afa1c844f68275012632dc131875d0eb61d0c073813505760adc3e688770e1909d60038cf1008e33940248cc103c2331c02080091f91098e0238ce50082014c004826280fb001c678812700f9)) (q (ReplayFast.packedGroup 6 0x19e436e8ed90eca265c2cd89ab0d9a1adc19780dd1b393b664dd85d70bd2252c36786b906d23b6278bc7370481049609289bb13470f3c2eb85df20a2252c0ab89ab0a8a261c31f87370bd2177c31e89b30826037c4ac86ed13461b742198f16824b051c38283c9024a408c4d5815712960e1c171893713561c142eb85e90d9a11041978873045a1e941748ce51251408e2f284150822105c2cd851f05d2406409390230931049638285d70bbe17942098411132e19b489b863f130e18f478884d11e463bcc0f084490249451e1fb88789b630ef46d8514185ea0de41964d7585ea0de41f383568ceb17942eb8011003e45046ba81e12296034433a8d9b228e084445e866111dd451e4dd8661125135d68a08011003e452c8a480d10422451c6ba5141932e084446a48f7a28223dc10788b8a297452c474820d041e22ac174896ea297085410b821110fe0ba446551499252004400f899701a202f46ba5147817a22f280cc5e50bae105420884912032124a8a2c8310b79450e07d8144a28308040fe88caa277166420a8417227544fe2cc9122a27b1ffc427513b83b644ea083cd9b020e3772491c65b0cba248a30ec3e90c3944ee2d9857ca273187c3b75137932e196c4dd51358bbe17a40c98ffaa2670fcc7ad4ed58b2e3b52898c5c50af944be7b1843aa25b177c2eb863e9f5f11547d74d678b26359c7ee512b9dda171c78051298b8a17047c4512787921cfa4c8c4cb09a62642891c5b11f113fe62bc8ff89ef717447bd47698d921da2648c3c70cba1614386409389a6132c64840918126024288ec5b109c943ce2cc90f2916322c432d889c9fc741cc8698fe313a510d67ff90ab13a6083c51f425184421a741a085cf086a0942815d02b15720db4561511b8fca429c4f58201147d217e85d885f223307f41078b40a1e70f3c87951178b8604b20b8c16b1cda05c2889c65f0cba2952887c59b1c5338a428f510783f207ca882c5b307d207e2881d1310a5d440612f86869487135c26e8a42a1ff000c79a83091da1413e00a904ea1ef0f2c1d38406a1eb0f3c38d50f38e761c727dcc5930b7a3ee4217476985ea0df43b4470b90ba1c2a878c3f30b7205140fc818b196d218e42588349047208c4314e2b8c5642b235ec6670d8a1c822f9c5f30d7a38aa5d4c3bb175140861f190208fcf0e243f341e3806e078a876c02d000543ae10182111171438e2dd90e297530f145d450bf842e42fa871c093042e23da870c0130012032286fc3d30e410e9e1d3839f06554376357804aa1b304f40b54ba987922ea26c5ce1303c2362a3aec1db0eb943561a784290e82183c19750d3840616ec8398211137943461e98e910e410be62cf849085ef0bdc17c8f90844f08941138280a19f08ec02850cd81860092863c2f507e20d5a289c5850b062952190c5130641430e10b8215146943063ca83f70a8207e2445c3d1111542fe10188f29f97085c7e550bd8dfe1daa85dc203042e0844538460b8c1610a285cc16100a142d651d86b7148142c605e89e286bf0bd41af47bb912a1eea857c215144942ae2dd82171ffe08444e350a98bba10f23f2c215042e1f925a5cf9b16960eca84ec5dd0ba21b3284dc36d138942461b78a2490ab004c42a50858bd2177c37650559f6e0ac281bc015001205c2810c5ab030207ba807c4d119e10b3e1fb82ce8aaf155c3ed500d8b3a1afc38e4ff78d7241526c1c2f120fd36061f58ad086ff1a14376435186fe0e1417d4135a0ca04d42f64263827e0eca07bc0f704c504fe1a8813e848309048538fff07ee16e487e80d32066054a60dc21312d529ce109896e84830b94120486d8016403a07bc01b002a03da3e6cf89206d1e8635c8b48826b04d400f80f68483040c120834b214d1c3e65b8040869740cc17642cf83b64032120c241059e41cc16ac38b0c710b3e1f58241079e076c87e80d30b7218e40a281f9059e3e7c1d98ad1027f04fc3be42cf85aa0b3a120c2410696429c2dc8f690f421f343878213191d1f361098ba68f4340cc853470f8cba0f1c85380d3028a035433c8213016a31343878bec8efb1aa417d424186960fac7368241171e310484e865d078e034c2dc8145016a19e47b480d518360b7c5e7870f850a0f843d0424187d60d2c1208bc11fee07fc5b690fd01a616e40a286d70cf23da40fc80d518ce05d4183903318290c1e17883c1050a0f8416280bf0f5a1ebc2ad87790f461f040f48299060e0d12120c34b0716090485490fd0b723da45cc84a50d421ae41b48eda84830b7c120909b050a1ae405a902084830d2c32e838b05be0fac73690fd01a618bc2dc83c30206164c05a88790d0e1a6c66b800b0ba6360c1208d8106120c1c539870e86973ffc83987cd210a0fac5689091069640cc3be434b81a619e4142865d078e21b216ac34b069a0ecc16a8d70859f0d2c1a683b3059e35c2136c3c10b1a09b20fac0fb03e942a60ff8b06a14f084c0ff8b40a1471d3c813509d83fe2ca284dc1ff162d4256267884095a30e145685091841a2aca842c20d15251f361068af28efb083455243018efa0c040f44293877e0a4c18482ff0f9941f632e907c8c37186c30f8690a1072f3c1b28bde997b0ef438645758aea32f283fc285077e1d1283ec6b90e111c3e1e1870ea0ef0f9c1bf8406994f3d4c38483058f46) (ReplayFast.packedGroup 6 0x125428e8002917b165c26f85c8917306340ca80c0834b0d7c376401180220692458c01121e1222e008888a91470044868470f80221c3a450c01116952276008900c913300448084085802202123c9c0110f25224e0088cb68ecf00443b341a1802206820aec01102b922160088e9090cb0044432487f802241a235fc0110d7d1566008855882e700440b945ed802217b2012c0110049176e7e885db08c91d8628c854e8ceb3dcc561820d146917ce27585e98b1617ca2f2c0430855177e2ef865d0cb62e1a2efcc350cbe2e420e4c03f00d6072404e45d79cf61d84618454d87d6404a208c3c9017a2c32043c0871f42080458340c18022030486641e59bc6343c0d98d1681bb0034859409389ae024a048cfcb03ca2d5a043c203042e2bea03dc203042229a2011c37d1b71004600885df0bae18fc06e8087004601ec0f9401181ba0044048402381ba151c01184108123021c048441390261fea208c5b10bc907d62db80ca832716c4396407b882610442e385c500f503760c981f501b9064e2a681928bcb1cc439683f12109064e008819311ed1536894801103b623da248c3f10e6107d600882170422232a008c01105d207d2247ccf51f8110562dc837883eb124406e841503e904661f38118882b124406e808711090de639b900083eb084472f41938046034a08cc3791b71033618583b2810f008c3ca85b90325004617580110922139200fc6b91f7100664358ce30765004600c8011122a07ca008c0191242004400f849101ba008c2b5848f0b3e25f4761898b099607cc32e8f2b07d2021c33f8930803303348968019135503360088ec30022007c24880dd0232026c875861d0aa1007e20a841109263adc24a40198922135c06e4011892203744c8912d0bca175c3388019082610447838eeb1e46111c17589771242004400f80cd210e226200cc49101ba0064008801f225a15344d582eb05be347c44283e903e91536490865f12ed12460118474882f112c22b8d36818b031424940cb81e244ca043c0f11eb501ee03d91228047021c25d85e50bbe032c2d8884d082e3b5424881db122a44048948595126e008c2a6820d09aa23522a6c8b1114621fc0a78e22892312ec4268417092244a489185950a9a008c25d8ed5109a17a448d890b120622e40a7865b1c4517a647b84bb1daa21342eb80110bd2007c0ff81fd11de235443f88df0cb60ba435b80d1117a02f43668d968a9b12ec2489129109a105c76a85b10bd207cc2a683eb0e5e3b641e6892309b61344521889c8a9b1344481820112c112462ef85d70826104431f807b03e5105e2f285d70cda165c80c40cb810e032c248867503b616e448a83f703f2105c389854c8ceb037445082eb21c5124606e84bb082a104417c899081970374065873d010e12ec24886751d86367426b81f28ceb264406e449181ba0ba445040cb81960bac33a80908197037433a8884810f268c81180870922032c04885df0bae104c20885b1112618fc0f989290b2e170c4918f071dd6111c79149298022007c81885c90192137c06848938b3244fc1d2871e819724542dc8491010e268c2f285df0022007c33a91010b2a44ec49b85970b86032c011899a8ceb0fdc2dc81f9122a076c20a854d0a1e105c2cd89370ce91246043902313461c9c24885c501ba024410b8893042224a44654491922a3e24003849112461cd40484491922a105420884910b8e0242043c9a30bca175c3378eb7122a19c48118091227e213426f80869d6f17942eb8eb70ce140c62f285d70cde10542088f890932248c003499b924624ae6c681e11c29248e491892b0cbe266a811c5e50bbe3f9616f86868a9b43f42dc89370a990d461a883b29b3b17942ef8d9c9db3151c06f90da9127085410b8892934717942ef9030882f105420884170a1e0c844d14ec38bca175c20a84112096124c24a8eb78b3e19ba442c2031109397e10a887e9b3b1a1c699c0f1028929ce1de873e9143132c26e88a09487104c2088eff1e3a112404d8d68910b085444249bb89a6290a4d5c413082226ac2b984471367113c69c49ab8826104476e8faf1e0925be802882f0b79256621984ae9297200c2de4937a1fa064e7b48192922b076c7f244a98b7a12a441848ab86f2101a3aac3eb07650566260845f02b103763aa80dd12dd1d561fc89150eaa29cc45589298bca177c2dc83f7028a3da40fc80f10d0e44d248ac3f9012123a633f8f568eab083c47446d58b1a1aec7c2451585f6416a089c4c10da9037606e89bb0e6e090428a40dd8226252c2c983c101ba1f6c43a875503d224541728928922b02d428ac2eb11550a3e142851482270bac1c283cb0bca007c45581ff122a0b7c0ed83e9126e0b94494828f078a02d4142863906be0ecc4dd895905de1bfc32e83e10225037606e89ab11d2083c175896e935722ac06e820d11d1261e1e59140824b1a1c3ca40dd824a037404881d121d1064e2ef85e90dda051e1fb8cd0824b03740a38125012225bc0c9836d12b2064472f4193828e049472f80dd0122177c20985e90822073c0c8819312b21bb44d986dd1d8634cc75b8449130d268e2ce851e932f1adc6d84125915629cc06ec125115617a42eb85df028e004400f89a313760f241f581ff03c224540ed848d0b7226cc7c481f91ed233d489a89590dda))) (q (q (ReplayFast.packedGroup 6 0x6443438ffa8803132c2c28f56863b003c440802104b71cd40b4888c813f0f441af400f8802027c007825b042625c212dc00f013e100412d8215136d096e16f85e70bc21a1c23a41078ee615f2007c4010426041c007892d0956100400b801d04b60c742e3896301f64202007c2db001d12ae0838401127a40cc069831d8bce1784343422987ea222a09ac373077a0c7480b83930955003e083809f0bb2179c3378401001e007406481350e7a008448f865d016a258c26785c71b1904d609a802104b504d62ec85e70cde247c32e80b51b35041e00b801d020e450c0838229080640ca083c09f04520f34201840105be17642f3866f001e007406485e10bd604d468b8106845308a404f85e70bb2186400382e50cdd18660ed86190cba0b94478461983fe10063678619112210044434619813e1862367c09f0eaa1b3c2018887813e22b42f385d905ca19bc443865d000e08a2367c6cf07960ce2367c09f115a179c2ec82e50cde221c32e85d90bd61b3c72f8f46926f0dcc6d8491787e641b2483c59f0e4123fe2e8842c809304bc02448f780123f4a42ec5850d7221743ed48eb8c06180438c48e5885a442423fc47f08ee411246dc00d001206aa2f9c1570be51da620d8d668823164420846d582ae1b52354c4511f5d08ae11586a88d7b0f4c3b443058b3e1af2180c3bf06090a4e14b8292848b0f1418042218442091246bcf9d19690d1e1f0834685ef0ebc17b48cd877e41f2463c3c719c923162dc90c09187085485348c187aa3f2245dc38919f922d62da88a7879e0fac452c737126e0de2008d0e700220512447c73511ed1d56448861980421862114c22904561d52446c8b51fb122064728dd9118d05a62f385e11a21027e04f816911223b5449d83d506961cd430cc217114d0dae82e80d282d3027c0b4888106d6080c453436b813e05a444087e31f89027e04f836b04b7306c081821d0c31027e16f83eb0e6e0f3c7cd8571020605a483289ad1cde101c04f865304f2096a445c5b10e6121ee2be83d98a161dca1b5c5e70bc216c41b58fe506f10dae49e884d02d2040c6cb85c721fa14fc4618d3682d3076c6f24021911e223443d81690a86176400780210bd608940b58cc682d30f6443d888f111a0fe42ec800f004217ac367816907ae22942a1836b129a236c6648f9b07de22d21ecc88f111a0fe41ec888b06d63a3445a488b911e0f4449d88b487b3222c43d888f111a229475b83d907b6083c45a8e9103462312452c5d9001e00842f586cf02d2150c4a68dfc9117223c1fc8d9d11d521ee447888d07f217842ec85eb0456083c10988b511d621ec0ed8e8d03ea0e3446288c1028a0fdc1ed888b01aa235c4708942911f151c446c88d0426080445d89170bce176433788cd0bc217ac2a986ed12a2223c44388a50dba197400048cd8bce176433785e10bd623c432e85490d9a241c31f81f30d6e18f479c488d840222ec48b85e10bb2003c00b85eb119a22342e385490d9a241c7e1863f221207cc35b863d1e2a3bd42228f24911b22ec10989170bc217ac49d83f70aa6439c1e886ed02ea254444788a51cbe223436e842f0f8a207a466c2010b62179c2f085d911863b5445e866d11fe196c31f81f30c7a3cf2461c5e10bd6154c37690fc9177245c45a893b041e23341b988c307a222ec10983fb028a21ec06a80f11182235c470c2850cfe423440b48cd841e238445a83f70bce178400b802104263a440a2887b035603c44a888c11f86235c1a691010cfe3afc21988cc916b083c10088b49bfb236c6fe4ed58402084c44049178bc217ac1078201042623ac48b88ad0aa61bb44a84ec38cfe087a75bc593045608941e8832b0d5e36c2748c20f040222d473dc5b303f1378e2c589968e17162c35b870a92a3179c2f0825f0249250e10788ba911f084c44748e59bb2085c472415185e2054249dc1db07ee3e6a46dc93b1bc6236a49dc14f029a250a1b5c36b127625441b888c499c70a14814494d929a1ae46714e5f915a1ae44464de587d20f3c7cd4911a17e24426f1c15711853766108820f12d536be43988770f4a1f6414f839507f9367610789709b2f16cc00b801d1efe07e41f980fa9a6f083410988c69a1f179c2f0872f1a1e1cb249ec103127a084c4794d1783fe245c32e88f09a2334cc34380d2926319fc4984d0f87ea1a1a4d6c00f003a03241869052927b08040ff889086d70dac1b38365118d0dae461836b127925364a686bb13590d5e1cf835699c71adc4a1478d89821e3265bc893028927de26b89f69697444c4fc865b1401070e26584d315b906f60de8d191c66070c6f241bd969634440de8df6969706dc0da8d2c961b20443e14a4387d216cc7ce91050bea076c1e785cd0e76101c15380cc935706041b486dd07c63db24b0c013001225824d1c6ff0b161daa4cdc5b3117926461f98dae899316a4264898b886612da4bec5b9228d25de1f9891492c316cc04280ef03ed24de46f872e926303946ec401181da0042494c6e70dc617b2491d105008a17d2490c5b10e720fac397491b883611aa48ac5b31b5e00440fc490b8e6a240e1e9871c91ef16c42cc872f11be1cc2477c6b906e61c2a11ac02d00b208d41a946a98c521aa42f6405580aa042c0e28082808b0294022801091bf18bc38f864502e5235603a8fd29197) (ReplayFast.packedGroup 6 0x23d244bc815022a15244b342b7a1d205140ba80d5056d1fd63078115102a25a42d5895f113a20843fa892912c9205640a85950c1e103c205840d0b6211d412d89210e7219e436b85c90976152444b88b5115e16b444d84af136a20142c990bc916b238c47685ab0b261bfc24248af8e7216542d885c9112e096c30789a50dfe267c2c988b0912f11d433c860f112e260448685f501aa23144cf48978976248436b84750cf2225c44dc40f081610342d484af1a56149244bc9210dae2414207840b220a05d429588210fea25ec25d889a890b103c2058484902b096c49086d711e60fac40a8e71128a26bc37f860f134e103c20586770d72225c48485ab0909225e2d8840b00c2154c4aa8cf506d23b0240ac54f0c1f183c469881490fb1adc20848158a86205448485430a8e07f446e48158a8e205443e81fd116a246243ec8b511d9205645788150b5e166444b84bb0b91205640a8547116e21f446f81fd1105237e469860e916f183c2d788af117a22dc48088d3a20a233e29f8920916f16bc45788bd0a8e07f446948af8e72183a451c597168d226e204840b113d225e2c4860f0812103c20685cd21e6194c3578412902b150c40a854711bd205645a8897102a1fd42a3820d0812102c46784db113d225e2c6860f0a8e102420785030a02053c35790f311d9183e307811512be131c4b2425d8c16097438c460f822a183c47a895f07ee0184874853f21fa18f449e460f8a8e04540fe88c888b3103c20588f0822b116408a860f0426226a307c459112e04541008901028a097c06a898f1266102c206863d098e19fc7a6913d096511664518459114622bc44b863d0b62102420583f700c222dc7b48cd10a920744307895b06da3ac447d8ebc916f084c10788ed023e21f2451c8a3040222da451c8a3112e18f41fb80611276034c49e84c71271250e7d4863e927b16c4204840b0b8e3b7447d8f049277225c0a280d50cf223144518939933a152410788d8918b102c20684c7125212cc7de87ee80c3051403088c491f73ea485048b791461bfc44b89090b26150c47d890c915f225c87488af0dfe22dc2a18201121a164c47dc905081e103449485a90f921fba45bc8a304022422457d0e908b311644578547116e183e44b863d0812102c42687350c1e3b9c7158ef888b3225c31e84090816152447d884d0e6a12ec22c87f310921a5c34c86790ca61d7c7fe48b784022462457c201116d225e08a89750426083c44b88cf09be152442688ae926316a44bd492d9a5612e2494c409081618f42638458923f0c8438c4915a15a3f4c2e880090859224e36b8524890b224c24248b7841e22da47dc8ed040a2462457c989114625fa456c04308d701bc04e441388d6104c28041158402045244fc63d08b1222639a884d01a643f431784e122021914494484f8f9e213a08ac467041e04544448919116e23ec204840b109a1cd42a4860f0c7a3b9c77c862b1fe904561098467122a22b444f891f022a22ba48ac25f122a1cd406990fd0c5e010434d8928922b083c2c8840f0816103448a8145123e035449c88ed134a0f7433f8147096626d440285a90ed60e6c10f492981a6192c2f183f721d243f42d981db0b3213ec38c8f8b0a7e143421e492391ee10aa48ac4d11229247e204840d11492456260897a87570eac1d2879292230fd43c948898812103447d890109a22292237c3bd098219fc42141158812102c20685990e6a230406988890cf202f432f846f0fee3ef408a84b28d030bd41be868091e7164c2c689ae91e3224c40e852691bf083446e48b98c42140a45ac5930812103c21b86b7207922c6207840d0b561dac40e889c915b22b426084cf113522b64c784d5113d229e3e49008914b196c6b348a38812103c35b858b207a1082011c3f100450c962c583248ad30fc43c943258812103c20686ff0d6e0c942b4489d881e102c0bb852691330d0411a4893881a103c3b5489186da0dbc1b48aaa911f16cc30c81f88c1f1664305871f0e320e7c1e9860f20f20192305c4810c15003e1f583cf0b3e003c452488d801e229a445c00f116900460078010808b003c0224887801e2582442c00f11712206007892890cb003c46f482b801e25da3e6c00f12291e4e007888e8ecf003c4914763801e32da060c00f01811d5600788b08e1f003c45146cf801e1c3a35fc00f0f991a1e007889c8c33003c44c4085801e02122f6c00f0f2517ae00788928bcf003c3b345e1801e38820d0c00f03410576007815c8bb3003c4424559801e2192255c00f1055100600786be84b7003c2ac4173801e05ca113c00f0bd900960078024844b018c3b14049946e08044f14037806e01220b4c5850b4a1314254411f89be2132010c5950a9d007608f8144802f0f4c369400f801e0bac00785e70bc2176400b801d0042258c0b488f3044a25c417382e1123e19bc343892d020219744984225844a003c113825a844b24440b4c02112c6003c2f385e1044a24ec0a281691a66048408d8687125a19fc200896b0996000c6c782e7123e0a5c39e87151e551006010800f02d21cd44b88d3312c624b433f814501aa0b9c48f8555098e257218ec65d0801008618e84ab0042089e2d8800f0bc217ac39a884d1a1e04a478d85470dda0e0c11344ab863a244400785e70bc217ac8748d33028e)) (q (ReplayFast.packedGroup 6 0x287c33c87db10e6212c345c65d0d2218f4524466993d207f44e8464d840228f22f0c8170e9e3a0a297c20f13a1141e10b8a3c83cf079c02b44b984b628f2247c3d50f2511662d983e9079e1cec2478a42881b16e47b48a2f07b603ec532836d0819103e31e84c71e9910362a48de314bd03ee2dc8f6907ee3e740a281db04b616643c98735147a1d7c87e840b0c5e40b444a80fb01561afa205c40b14ca085c53187352065102e2dc8f69145e0f6c205840d1b6216e47b4836d145d103635b8a5f0a92085c531440b8b0e1634531854914bd102631790ee8637213426f8888824718d40914115822a080c10b831b11ea085417588828637045410882170b0e103c20690e9028a035418d88c911b2169420488e3081620143b586ff11da1cdc44b4409822a084418d88d90b4a085c464814501aa43a40ba852f08b21cdc476431b822a085c2c38147063625944b485a5097220bc449431b828e051406a90e9022a161c207840d0812267c2d2840b100a1dac37f831b1369102e08a84cb113510268748175022a161c207840b0b46149c22c8fb3106616f418d84cb13490c6e0e88638827719fc42041239f86150408cc0751ae1045608a81191372141c4d4831b12da0f3c1f58737080e048c47383870702252409d89568247045428389a90b1a048c4d88409081e07f40a789a11226140c25c880e8637045446e8201041e244c47381911342255c1b6831a8a5f16a4207840b081a43f406986d70cf224b429745a1879e3982283c115023226e42ce8123136226842d4850712da0f3c44687370b723bf448989490b42255c06f81fd11cd1686207840b0dba06047da89aa8a0f04544d081191372141c2f089570637045409189b10dba0c6c10089130b72168432687d08b430eec08a9027042624d42d08f5a8c9b045409189b10b52103c2058809056e14ba2f0c115041e239c66a88b0897316a4207840b081a3ef4404852702ea35c429280d50dae1f7425c4507822a0dcc1b683771292255c35e88e6863704541fb88b086330fc437287328247045408c89b902460c6439b896d06361e544584473817a2d1218dc115023226e418c873712da0804489872911890c6608a81230b6a1cbc1f5896d21fa22c20dec7311f9a0e7c2f0857d0c8e1c7a091c53f022a1bac4ab86e30dce04644dc8409081a23c44d4858d11e61c8c0918881027625241e986690bb22194493871b0b3e0f143298995048202f4454847310021ea45a288dd126a0b8c4b6413b8b1a0f0417886bb06d2055c6d4850682471c8c08a89a90b1a04644dc85d30c8a048c36990f511bd048e08a824111521a0c49a89a10c9a191439581191372102420683d310ca1c6c7fe8571132a0ecc260813b0246249c1e280bd0cbe11b43458b4482470c6c18c81150566048c09381bd03b2239a479c1150b6a04644dc837911bd237608a88dc91e3045408c89b90b6a0c9446fc96d11bb43a4458c2011225168607888a88233045408c896d11620fdc2d089b1118b334410788e68b4304544d085a1116304544898115023208044b648158cfe0f9473441198b261bfc08a88c51362046447388b1122626842d0c5a9056e116208cc115118a26c446e8957023216842d58f69122504662c986ff081e10343e4886b08b205d440a8593022a04643ed894888b3164c37f845891bb045436e88df122616ac0c088dc91bf045487489a102ea16a446ec5930dfe103c205840d2205231608a88c51341141e204840f02ae141a462c5b5022a231447381fd041a244c45480cb126a051406a81150816103433f88dd10d63ef425984c71309237608a881705d2249a462c115091a244c0ff82eb115122e60a683751f0d22de39e824090cb1c8c432401187ee004245ac3f70dd63d22457c63b0df5227685188249137102c20685a50961225e29f90fc9127132c2de481d8ff245123fac0ef01da0092307c3810c71121604290e8854303bc15043258b3a223215dc5b9001d0ade0ba90e8822b0aec08a82b70b1a102420788b90649045608a82b70c1e053c0ab88e31ce2251a192c4850576183c08a84750cf20c94402899f0816103425985ad01aa051448644858576183c08a825b136a11d433c8325056e103c205840d13462014257899e85770aec2d582b70b1a0454204840f0816096c49086d70a4a121440e86ff0c4207f447685031ce2055c4a742bb864a04543fa81150bea035415b840b064a1034882817505761634204840f12421b5c295881d0c42140c0a7815711b239c44a047f588ea248433c86d711362412192c11509760c942bf8b46864b183c1928981022a096c49089890dae1bfc4988484864b12ec08a8b470b2e166408a83250fea16a425e899912421bfc40ac6d709091fd62cb84d1131d0c963078993097a267a08ac11512ca04543fa88f5064a25cc42684bb0e6a183c4b4881501ca24bc1fa822900ca19e436b889a902b183c08a89690fea23d42d5832512e6213425d873512be103c205840d096213dc40389531f66224c0d647f5822a0c944b9884d09760adc307896908161034874814502ea035415d8964864b0adc2c586ff022a183c4b4832511ea43a40ba87f508b10c9615b860f022a25a42d583248feb16a44b242b7822a20544b28115102a183c4b4895f081e102c20685a9098e225c46487f5056e) (q (ReplayFast.packedGroup 6 0x18bc0d2420796f6209460941f58c7a3b1a0f3c21103ce081c30e81f5042a272a0f3c6710422144c2db820707e63d6c3ed88e903ce02e42dd84350dc624ca0f3c513042219c447482070fb642ac2db83f31eb61b8c0f389d491d308544e647db8d6624d23dfcac7138e02e456741e783ce2092371c2d3082919c628985b70196081a330c6470ce1144e85d820706a316ec1718fe28437106c67f40578cbe015a103c8ed06a223e435982070336086c54e89cb15ca2a2c3738adc84371acc0cd821b141224a42898a55078e2d2c4dd88e9149d0c7633f831c83af075c3ed461d8422080c53a435191da23e435985bb1fc6066c1a88379842208544e043518d66084449a86611265066e1f585b503f2066c30e81db079e1cdc31c83790e5e3e7c37183508cc3160c1e386610e1a1efc43987fd017a015c4e641e78cb6079a431c8630b7911ce1e38c9110e61e9423948f189a60f842d2845f0cfe23c249dc211203d082e1e280bd0cbe082a47cc2eb11d9082e26988f90f4e2d12103c2070416086c53a4939850a0f9422f867f1bdd23e62c188110f9e23e249bc215138524d610a89be926708544ea41e7817a079a2bfc21513d9144e2bf888b0a25193e3278464847f1b2c0b3823e9263196c32f8a94925f196c32f8b08920302dc7c9464f8c9e0eca08ac4c11201018e031811489bb13744fb48b9878222e2447c3ef111d0a4e37f8292925b0ee46d741158c460452494c6b313f123b610b88ec899b2b7426689ca924f0844561491d87a6176438e48ed91da246626584d318e9245e32d8cbc92270a241458464921b16942d38b3a921302f44fa49058a7e35c2480c67f0cbe1a5247ac1a103f123ce1dc902691db085c476489d877a2272421c3c7108523b610888ec84a316f433f825091db2a64563867f11da42ea478c285043d23b656385a5158a117c2c1814501aa239e4a584b491c70f6c1ee8be091570f9c45547438efa1d0a44cc6231131237e6ad8e4f036a386221cc625087123763778f3491b31c4c33281d291931aec5b3456b8ad6435a41dc5b51e8519062e8864081af035c06d8a768eaf1d5c41d475981ca28e22b6c56d0eb1226e44d90fc918b0bd41bd835891631bac1ae42f98af20be2454ce871ecd0a1e1438916913714fc8744105820a273c0a68a1c912f426c4e3489186ee424243fc5a50f19200e32580ab08c91f7640188910fb920de5e983691789200e448837706e62aa23eecab706ea305a3a6d09718521adc611474b8d6e14122b9c5730d5226cc76e4069813a347c03481f687530ea47ce887e8d671acc2dd82e52235153633c86d70a99081e4e5820713c51d2631e86f68e8721fc1d9415186ce054236cc81d00ad1ace17286b28b9f1d342e746b3828e42aa335c34b0e6e037a0b7c015001205ba1a5c0fb0696084c44b434b8e96037c3358735069519ae3a580df111213b639a830c89731aec37e41498292173a14ec3530e861e72118c65904620a72183c14b0e92173c35984ed0db219aa128c8030f19087633f909282a719fc3c640df82a603ec44d815301f6094406f8bbf106e1f74646821d0972304a10ec0b5043a0c1c44dc1ff16d50c1e7388c3f12421b5c23a8679220a154c0ba830718c920de0a9840b1961087606a80d7028a2daa06fc251043a20dc1e684750e72248416e80df081120de0a987dd191908760a980fb05ca32c410e8c8c82a720dc16f81528fbf17543ef476b8b8e125225cc7392065054e41b876b02a6094407d87391ce203f425c85490fc6226a0a9c8370ed6054c128489b8cee377a0a9c3e90b6611d40a98920906f1dac12880fb042620da44bc1ff167d0b1e1e485930cb60b1c39f446d883611b2446c7d911070db4813483783fe2cfc2a48c8518de10dc35b84db0c7a21c4439875110961bdc67d86968ed71d2c1fc82df0ed51f8e35c86b718751d2e3a587dd842603ea326c3dd0c991dae07d874b0816304417288fd17791d3e40b9099106d1d2e07d821519151ca626d8cf08bc7169463f431190e20bc418844b98e522c5406d8b5c824b17742f1812484a3094407d820d15e1094607d82130971045608a8250829304540a44221822a08823a4c1150e95173e08a85ce8e8704543a4472b822a1d0a261c0db0cfe0e3a25cc4b90e562b2c3a7872b15c2163c07d865b016e3f7443987fd09862b9a3a7c59708ea2d1c33c84bb10820b9454844fd89fa069a1c8c63d0df50e3e32d84d510861a541c8838f1ec11cae10680fa8e53035c06c8c048e3718044a146e78cfe036c84743019ea61bfc18090248c9b0f6c5ee43ed83ba0fb40d545078bce1e5225cc0fb08160834577440d8b4a2b9a18ec3c70639102e10a80fa834b24740d240fb8c9a103425c89d101f6298c205850689731034108820f0972298a205c2e5042227443268145081a14bc51e840b05d914be1fb81db079e105439b84a51f3e444487e440d8c9a14bc51e840d0a0e14be172852e8cd31adc0eb84368a5f19343348a3d042e1036531840d0a5d1b4e1b68de28d171ae449b466993fa2994334881710e6212c23a86790d1519a64fe8a650c9a05143348cd5145e0b7c50780d507c2238452c466994c608444e8464d93d2193436986690dce1f8c53146e7840627a2369c9e90c9a0b944f4864d14ca27f433489e90406164c5318e7108ea) (ReplayFast.packedGroup 6 0x1e3460684e90cf216742be87951e9e1192203c087076b0eec2c880bd0cbe044c1008801162e1ea45a24115822a34cc1da411581160ed42dc8f69176e301c6308925017a197c30887a30fa604521dac20116bd0e3e2688cee81b30dcc81340b982b60584012408b8172022c237838f11a603644e581ff14e9036612d87390ab2196c172870681af035c54f80d914d50e3e1da838f15be096c57280df07d6248439c86d70792110435b88711692204c1b186d5080e0f2c557438f871e0ed62ca84e1168d0e3e12d873901be0ed41f485f5220a03540ba80df08ea248433c86d70a1a163c32d838f05ba1c1e33980cf1252366a286caed15d616a43c68d2b1f050ed628685890e0d0e3e23a89210cf21b5c1da89cf071e2a821dac65b0d6e0ed2383c50d0ab211d41f589210d6e196c33c86d7076b1c1c43888130ea23e1472a8363080e0ed41e58765020915664ea81ff14fd143653c81ff139d0a5636a8781052912f62cc873b0b91086e05e821a88df0bac045421b904a163c0ac420989d61d2a0eac4eb114d066e1048a7682bf10847db8f8281df0f74345408b8172022c0cd81d5158a23d412f8a9d15ba19fc1ee85b303b6051487483f701aa03bc076848f15ca164c3458aaf07a2057c55d836d1b62086c35b854315bd086e55d836d07a22b8446d81ab0dba22840a0870b122615f42ca8ade82bf0f742c9868b155e0eec3ae8283058a1eb43d88f530fae10dc217902715be1abc1b1815f1bb5075605c808b03aa086c0cd89c707ee123c56782c7158d086e0ea80b90116066c2c8825f15320fdc2478ac7159e19fc32d83c90e1a21cc425821b15850fb631086d483ab02e404581d503360fdc24787cf0a1a12f42ac83ed0a860d2a1f6c3bd0e7e21ac7de846f028a03542c790e900e20fdc0ed85210b521e3433c87950dae084c4e083ed11de270a2acc213139d12f62c783bd0e7e21dc3ec886b0dfe12f41a58e8d042627141ed836d07f913de1b68db0897b117c236c5a91d110756173808a833711b40cd8ac50cb63f74439884b03aa2b12236c19b08da0ef439f88731096075632d900f03e5066e0cd8ac503aa2b3a10dc4d10c7a1a3a0eac59107aa16645388559109a1cd44888ab709761c7c54c81f3158e194c072845f0cfe16b427b84b5159620142a187f904362b220cdc86f08da15640cd83d50b321cd438f865303e61c74357863d201e0db40ea884883370804537408b8172066c48b808b127a2a1c25e8ac4927b23d404583bd0e7e21cc3fe865b0b1e24a4089850c922f02e40cd808b122e2b14543825f153205144a58ac6922f02e40cd808b122e2a2c12f8a9d07ba051456e893181aa238248bc0b90336022c05c825f122e2a042378a8c922f02e412f83bd0e7e21cc3fe865b0b1e245c54f80bd0225245e1de873f10e61e9432d80bd0c2123d610989ca8117022c4448acf0f9f084c4ea450d84262732045c25f0116143208ac36d1d05022e08a808b159d1efe2d4845f09823b0a08ac25f01162a5455383dd15d619fc08a88451ebe1b160a280d52125022e12f808a8cc319845a240d181a204aa25ec7050f7d066e25e819b0d8a2a1c05e87051262163c40b894510e51b160cd87051262163c48b88730ffa080453480bd022629da0cdc19b097b2b14236c20114e9066e0cd80b883e3162422f84bd08d9066e0cd88f50f9e29a4535865f109a1cd4362822909760f4c33c8a7703e629b42c880bd03e2044c53c87f70a863ef43d38a7a8f9f08045438a990cbe213439a86c5045212ec1e98679158e07cc5558591017a07c40898ac90fee150c7de87a715951b16488808a83370ad40cd850d95ca022e286808a8cc33f5c479408b8b62166439a83ab011619840dec7310e5e029c3178041129a1bb20cdc19b11ea022e2d885990e6a0f4c77e871d0e3e153c3638f7b0116064c29981bc833724f415a87dd071a1b14339819b12623b5a362c5b10b321cd41d587cf0cc30e7c38e871f1c5e0c8436286608f9f0eac39a85990b621cc439787cf0082253629984fa8337066c55a450d87e216c42cc87930e6a0eac3af81ad083e143249ec93d07e223d44a3c3d30f2524f649e8aab040229b249ec3f10b620ad40cd81ad083e1cc43e788f5959e21be1008a7e8f9f16c42cc83ab0a1b01042f8854f09f6143438c419b8e6a2b3c54a909f06e6409c3eb884b022a2baa066c19b01991e9e2d4845f097a2562261c5b711e90ca619481e8817302e44378ae30f4e274c57487cf15e6130c16e8aa48f9f21bc4a387a790de0ba405cc86f15c62a4c3d389d304821cdc05c47a78f4e0b8c43747a795262a94571865f0b220f1405e8b450f4e1f3c49e494b81aa13048014939898216b449c486f886a25245718acd10be2a94574814501aa0eec437884510a23ef43ec8153204e16a47a28cc081732ba405c8af2929334cc42f49479e2e274a437caa510de18f456c49458ffa044c5634941957a0db4563493d82262ba2494c0b7017a26fa42ed005105d1a7e36e885c86c30fc4399869f06c123e641e88751022224a476c7d10fb73d7c849467185d20332284c8130a110a262dc83f71999027e43c8289013e215230ec17902ee2772066c5b907ee3e74874814503b60f3c20a86391f3e0332198c2f50d920cc40afc16702be18643fa8d708b431bf435785a08a27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c209bc2e100962e9c0618bed026e309c0a38cd5028a43a46408c8b189a03540ba877107c20bc410e86dd1f4e1eba09bc04b17da2d041f28ba7050a309c1e28137189a0bc464085ad0cfe039405f8567043e06862638c70826f012c5f68b4107ca2e9c06183f1026e065c2a286eb190e055c2c686bb1902039410e87ad0c420e0c1ad82ef20fe1594282413780962fb45a083e5174e322c2d58c810cfe039484987b30ffe08c463840c3860a076c0258acd174e16e41fb8d33028a43a47ce8bed01aa03b464082850cfe04dc1e98227189a0f8484987ad0f5e3d7c3d186210ea2211418781a11eee0cc463c80c3048e321c0a7858d06c2194c48386af0a0a1bf42b1868d0aba087a1b0cc810fee31c2198c3c51cd50c3e1e980d517da2e9c64581ab11b616a40a088a1060e206c7cf8c790c9211842cf8650844f012c18281371902051406a8d3317da2e9c1138e8d18f2322c2d48306826f34cc5f68c810cfe2e9c14283c521d205d40a280d5159a309c0a68319189a0f841b382f1212602fc3d687af0ab6159438087030ef21edc3e0813703d222e41878343017602cc2fe822086333a342a84307878a197c05e81531f7e2d12182c04b22322b32123d04709de11e412342278b3e0fdc2dc83d303b61d7449f90e9063215f40d18199087a411c18286630bce089c3ca863311890a6629781448097012c69983608097012c183829906c201cc1fb85b900962e645be83dd0f7e2ecc1dd8147028a43a47ce8bbd176e03540768175031619fc04280c1012a1b741cc8b8f06621eaa1cccbbd0dba0d9440f87c10faa409a1b0c04b07f2021a14cc04b05320c1e1078a9285330fe466a8086848f167c3648167084a38a2025c20f009508c6263898a82931b546d1831280970b841fc8091077605240a280d50096249412381470461091e1fc8091048e43a40a280ed010a02541fb85b91f3a062c0608073124a05d406a829906623a0c3ea83070ea230445ef86dd07222fd2198c3f70b720d8c194cf5904763ea485090b8860f1f443ea8f5f0ea2209214cc92507f21dc474187d11ebe1ef414c821d18222f7c6d98bce853332a46308db3186d091e492814501aa08c65528ae90e0e2afa025c14501da035487485b903b6167c7468cd50c322a9457483dd043a1ec43eb83fd06c620141e982f504761d740258331127e0cfa0a4c201077629f44878b1707ba0a1414c8361166605241e98545075a2d7c5b288830cfe16343e887d30fae3d7c3bc884b043a0b0440680d501c60384123809b071204ac0578661065207a432b865907320554183414984020eec53e8b17050a0a641b08b3307f2024459482f1050a0f7448788830fa21f4c3eb8f5f0f8e1de43d1884b0ab61c043818b5f0cfe203410e87270582038c07081e90462091c0a443618b6a0f740cb86eb0d0215145948b6506e603643e887d31ebe1edc1b082ef06250a661008b1707762da414c8b33075a1b7444187d50ea20e445a6429984022da458b828507ba29f41fc809105320f4c35e837d05ea2d942758b5f0cfe16a44248845101a026c45d8637110a06340ca812b004a077c054835e8c6f0df41e9863690930fc47af88090582090c8638df11fdd0a661008b29162e0f741cd8201162e0a141ee8a7d07f202443e887d30fae1f547af87a310961d445af867f043a0b0406a82430cfe2ca414283bb06e620341c1809b0e4e04ac14c8885045a0d7414086d7115d209610e8ca918c20db483186af0fcd0c660538318901b12ec7a6863d16991c9e057880d0ca60a5c39388ca901b1a54393c4c716991b1633f86c48e4b125424b842508c60092356c0e50cfe40843c490928c6f18dc0ec46878c7a131c34b43af860a167c341868510ca17b4343840109e21ab439389070a3e0ebc16c470f8b5616b4654463787e2167c0b2815b06fa3eb46dc86370dca21942f3843d0e3e1c3c39284610ca120161b98ab28bcf198c33385e68fef18f426386988f97134448d47bf87f2119c10780908cc30ee4330478590ca1cba3c0ccd30f0a4082194c7d10fa61f1c3bc87a305de0ca23bdc0ed013602e40ec411585c211ba048c11518f2022c0488b5707760b845ff83dd028e05148748cd5194a03540ba8ca318b61d9633f836d1edd1c1e142867f058a1ec43eb8882812304540f58090822b022c08a82e70e0d0c4e1e083128e970f0413686bb0ef51c3613687810da90fb61f6885a8e0f0b84383438fa01e213c1c74707974e2fb4142870d189a0f843838b41028e051464580d50f7e3202383cba70e0e2fb2386cba717da33545a087079272320208ac2e7022914361008b6c88df1cf4308411585c20452047c08f00490ed62608cfe822b04545a7867301161cf46818201076a11bc28683891dae0eb4308c5b907ee3312237c92505fa1dc42378b7d0bc230521dac20119aa021c1da8b5e8a1b31045c78771113a2f3a237c3b7204e1f4c7a9873f1782360c633411585ce0452203c5ad053f03940a941158116045414f84071a66021a203c591017a080432f84c108be11c43fc88471a66197c8078b4c87370dcc741429f880e16e40a381451ed2035407683bb053e2df45de8b990b52054c446880c853f0eec2c8814501aa0fdc0a385b903b6117c05e865f02261fdc40087fd1f7a1ea45a2829f18220e6c2d4846d0f96) (ReplayFast.packedGroup 6 0xf2c455440b8c66140c04f800f0406102c1088a7b05d22c1482886368ca31a447c786f68c6f2dac18e8b5c8c67080c281809f001e0bac35980910afe08544eb831d13c9023e04a808e8bfb084453f45df85d6434a2b8c31d14ed140e04f800f042e080c1bcc90d0b0e2cec1bc867f0b7a20d4239c84b0d2e18f40f9437989962cea194c00f0fc9070e3e880d50fb5027e00781c3013d09462c28c9109ae17ea0e1c2eb040608544ec409f801e080c10b8b0a801f027c0e190e9042e003c1288bc5091a2f3466a8bc30dba05d45e585a50c22132c39b8bd10b0a16f4417880905ae2f1a128c2eb04a10ade2658be684a3051c5f582a117a61b742d190e902ea2f9c2c384cb0b7a20bc40482d717c5070e10b800f013e070c10a8a028387070c17283e91cda123433583870c72094410a89ee84a3161c2d182151426205c43a88110b7a135c50341c3842a281204fc00f042e027c17582111531027e1bc800f842e027c0e1800f056e184439b82e5028a035466a832904a230d460e88f11721094626585a50b0a0c741288b868653177c5c48c3908e630ca15bd0e902ea051406a8cd5028e0ada007c1c321d205140ba80d519aa051c04f8217056e0b942dc814721d20514007817501aa33542c38503187230fc60e8c310cfe132c19445038bfa19fc265831d171a2e045c283298dba217426242b7984a305c61085a30dba19fc265858712dd070e15b809f0652051406a850303ce070c33885708387079c2c282111562103455781c304a1140e15b832905d2027c19485b9001e08442818ab08bfb2e246158c910cba135c31e8f808a072ad418e8a828653027c10b821115550ade04f8217056e08541728a14856f0ca404f8217042a28544f88299056e288a1afc6ab05f50ca604f8164856f0c7450d42b190da35ea0b2c211126d027e04f828b02c90abe0918e790f290a2e1c482a107ee051403990e901da02142dc809502360ca20d2c1450b720fdc40d8f9f1e9e1e520b2c16505ca059410b809f0516051c2dd81a5055b0e2415641a587a21cf40d2428b828e0d2c2d183d1055e08545128a3914761b742659007105e202415b82b082cb027c0a383f706be39b433583f721d205d40a2829919aa16e40ed8cd710f202ac14585bb09ca13740b285a30b0e16f44178809042a18cc36e852909d215f42cd867309372d2c495428b8b0e168c10a86330dba0a2c2de84cb14ae140c52e435f813e085c0a3834b0b4617f41e982af06be411c3298587042a126c51c435f86960d7c2c385a3042a27d45128a3907c21b7426585bd105e3d7c404821d19ba3e0a2fec2150bfa28e21afc2151475027e10b809f05ce0d7a281d055086d0d7e1758651042210348748175028a03b406a85b907ee076c5638a871596161c183867f0996140c56285bd07a618dc417835f200a3e7c67c465184220bac297814501aa2b1c54380cd156d18de2cf83d31f3a076c46d88d7127e2282066c67f099616941f0821d0b061eca04fd0ab0b720fdc0ed80cd0d66027a066c0cd042a08444ea89bf063a2732319ca3313e60c74515428b905e20c44048f53056227ec40b8a60834b0fdc0ed80d321fa0104317828b034917f6520831d13e9140e567831d150d07c620d81f103c2140a2c1c8110ffe3d442de42ad8d92411c1568e66898b169426285bc875b0db41d6457787ae098a2b8c2111569158e05388031f21155e265858304a10a86740837d03220a843bd440d8b461032297c37b1169126e265867f10c61a52157c2f506fa1d740c88d99055e35c21fdd0611ae10eb636e870a8733051c1a54371899619fc36e896e86cf0db4542409f813e43a2131c1db07ee034c87e814504c643a2181c2f107c241fc24d43018d721be442c885b10123d4c2ab429387ca20b20d0c2eb0341091634d85d11f5506861738293048a2e9c18080d501e2012c6408c8f17da19fc0d0855486030514149c2e705c209145a08bed07ca2e9c0258c8f184e1974142829307861bfc65342938f5a0a4c640424585ce0c046998245171e0c045e783dd009631040a28931186d0c0612282ff84022ca2122c37305ce0bfc699804b048a2f0417f83b7182a0f7481387d11ebe1b1465642ff80960914286429381ca0872122c2e7048a34cc12282ff06ca0dc41498a9319aa2e62149c3fb06e20edc149830285ff012c17f8b7d07ba3f3c34542ff876e0c041ee902705fe1f4a180c5e1041e0c044924303a1060c0666a8aa4848b0b9c170824485270a1432e86ff05250bfe32e82850601091665f83b7010e0d9c32e820104890a4e18182ff05262342122c6ff162e0a142c9824505260c0a1b3ccbf0bc10c0e37f8b3706060d9a0eac58b03a90d9e80d829a86c30c043e941af801a00240d7435b9a5e06fc6fd435782420512131cf9f04c50cc628e8280861f002c7f4430585ce19ca123c1670021046e08d8144844f15c42bb87851f99012e173804a826f0e841ab40c381821c92048c3850c71012e17582e100962e9c0618bed0122313409b83e1028e05148748c81191603540ba821d0b521b743d78fb3044d04de0258bed19c2012c5a08091189a2e9c5f683e11902039410e8f5f108a1a1c63840918186012c0488cd5168102460258137018606c4048809b17da0f945d386810c6e1c3c640817501ca2cbc10e422785ae)) (q (ReplayFast.packedGroup 6 0x20cc3a882fb0d761d2217dc20313b50be6101857e8597080c10a89da856f06bc0ec429b8c7a135c37b854d0d1d0a660ab85e284170bac066420785aa03320c8c3dd1631058e3bf839a82bb110459540f590ea204404a40cd842e015c10180cd00ae0b843f240cd86f22c2a04ac5a51125024e10b82031639015e0ed832900ae16e40498095053205141fb80cd10f202ac2dd84e31376085428780f4819b0254874818b19aa026406640f58ce6033c24d40cd828a0fdc0ed903308060b4c165907b0f29025602b8095028a16ec39e836a812b025402b82ec812b0ca402b8093028a16e42a2809501e616740ed80cd0a16145c2be8465205a191c39083a1090d03361948545028a03d4157809300ae26ec2a28cd5112a033204ad05d0f29024e87483290b360fdc2dc805703b616ec0e680930aea335c2be83210a1613948874093812643a40e685b907ee0ca42468057028a335414c859b013216ec3aa84e5084a02547a78895211219bc31b409585a61e52049c3290a8a015c26e815d012a026404983d700ae43a41fb81db027e3ab20aec09900ae1aac04980950b0e168c19481450b7a03cc07a882f02ba202487486d70b3605d40c880850a52225421284e92112147a04ac0930129048e0c89056812b40d487e409380ae13748748057012a048c19480990b76064409f902d112a058c2cd83f70b72076c2ba88790d7e18bc04980d282c71d5421280cd8b760a3486184e51f4a15ca04ac32900ae02642dd90fd0f2a0fdc2dc90e919aa062c04a8879014e0bec0494095a1fa1e542cd87550d0a1a0c0b1842508020ebc28f871509ca0be2049c46303b63d6c66b80a92196419a02bc057028a03546998cd5065215140498bdd18be2e5c2d2831d042e0c1c6328c4b05763162049c32900ae34cc00790e902ea051406a8cd50a8a0bc40498369012a0f841038299019a0f0437f883d10d63ef43de87c706860a1415c8bb110fe2ed2103c29b042e17a463b40959a660ca42a280570126161c5bd8bfd180a02f432f821702262fac3fe829910e6081a049cd33001e0ca402b90e9028a03b4042809507ee16e47ce815d0a8a062c06a8cd501821094028822d06d2024c10582990782033435c831110790a6e10b8ba48417082c2d2821718fd082e10b840a81270ca402b85451a662dec60285a5042e2fac14c8c1304a22fca02bcd330536168c0078cd500ae0adc18182990b0e024c10584a91735082e2d184a904163172181c303042e2e4a181c2170416311215bc0571a660a6c2d1800f19aa161c5b78bd917ae12fc254821706060a645e940579a660514874800f02ea035402b83910532161c15b861706e10e4615b82170721015e699829b001e015c14c861716fe0c0e2c385a318023024269865f017a1b6202bc057042e2dc202bc5870b46085c48c881d00ad0a6e69985bb05361c14175846e85373354699814505360c0c10b858705d6168c06a8c47099619fc2de882f1f7a08c4621430397c20aec10b8bd2853734cc00786171a66051406a90e902ea003c10b858705360c0c1c8829906e30dc45dc439187c20bc42d18ba106d21b7433f84cb068a160c3e1430396fe0aec5b8429b9a6643a40ba800f05360ade1f082f10b460da436e8303068a15943c7429b8b0e0ca466a8d3307ee16e47ce814501aa43a40ba818b001e03b4042815d0132025421280c100a2085c116829b053230245fb83690dba13146f683908537003c1e0858705e2168c41b8be70dba0adc2de882f106220cc3de90050f461d441a286fb072a1a2414d405797ca2f9c05e80568d570d2c14c80de8ce316f458683448bf702f417883690e9517a663f85a5060d0ca62c380990652085410b8cd5028e03ec2f48a1d147628b414c861714c117a61948215042e051c07d8cd501321b1c14c84eb0b4617ec0ab85e9029219c22fdc0990d561b142fd46c781f628540a48a248d8b132c50d46ab9446205c4f843298d560ca2066cc65177e033465546ab891a1a7e2dd854a86e3168c1b8461786d21a7a2f1c3691afd14563ca837f814e1452194cd33001e026410b814521d233540a380d502ea0ca41bf85a30bc50dfe205837f18fa0dc4624440b989631fc1f0867f0996160c3d9821d17490dfe0a486d5102620cc4498c4682930bc41b4814886532f4c5f48beb106e08ee17881488133161c355809921560bf404c80d70d5616ec4a4409f8422132c5634099813e026417e822b9a66003a04fc2030d560bf411d840b0b46027c0f984d70b7a20d4425863d0d2e19fc115423b85c20262115c2171675026635582fd06521aac2dd87e519aa1d541fa8cd10fce026439e8cdf01a60586350837e81331d5404c838904761f9c0b090e90b720fd436086c70bda1e547a7822b0c2e0a02355c2fd0d560bf437c82eb04061c1c36282fd05be102c2d1825103e51c1e10a89d68d8b0bf436286f985be003a362c2eb070e080c31c857e8d7b08544f346ab85be035a1a8c2fd0c720e1c1a880d68d0f15ec6f04181991a060462746818a160b62098c05b208204c2146c1cf21d108ae1e985b907e63ea4115828c8ce30854519465780b2214c12446379ff2147a319ce4f1da206dc70c44cd89a613322ecc8db21d10cb636b8b48851b0fcc0ed828d0bb20cb203cc079055d035e00785df217500d606b80348a07) (ReplayFast.packedGroup 6 0x2f432f838f163d04fe3a8884b07e2194208fc3b90b22130405e865f08be11c440087d90f52058a062c00f023e050c062811504022da2062c143018a047c0a9825f02d2304c655813f193d05a6062814302a6097c2a9864d0b261a2a0b2c20116d5054e10082e71609050e007811f0286054c08a850c82a7050c062811f02a6154c12f90e902ea15240b280d9181e05245f041658fa21f4c3de86211b661b5463141538286047c10082e71611050e062811f0286045435c83731f2a21c43a88e65001e08045a64143818a1ae41b98f9510d621c443b87bd10261d443ec86d501b239940a1855304be43a40ba8db30a922f6a0a1c2011c4d01ee03d887082470fc47c640c5801e047c0628c41187e0eec1008b2b0aa6097c8748145183a238c5e88c3902ea03543b240c5801e031461e859304022c9c2a9825f183219341b68db10a921f8a062c00f023e031410081151651031608f80c50aa615241738b8b075a2e02062c0c50976137c2a48201164a2c8c5908b1f0cb6117c3b440c5824615242c983bd0dfe080459280f509d6110443588711026140420c8b2308da117422f8b210b2e031208fc11f001e012c2a4800f07aa012c48883d50b321cd438f871d0cca3a1c0b9869b032504fe2078cb301b104c631e837316c62c5425c885701b1047e08f81250247080457b411f801e012c08f8123024b003c18d804a8247003c025859904022bfc42687350a9212ec12e8b0315fa1aec20d863d225622a477c40f581ea2c9435b8b2a81eb1ae446440ef8cbe2ce206bc48305a1032e0078240813f003c45b40998b561bfc0ea40358e7a00d2049d03b041101f6224813080f71d4473240578cba196c5cf4035801e090451f401f9902003e02b8099003e00d416d800e803f007c2dd807b01ea217a03dc01f0fc9015e01a801f00ae003c6998217042a285202bc035003e024a01ac211042e007c17e805701ea16ec42f90e9006a0d7c1a181a30fba051406a85b901960c4c0f381db156e027c563858705e2169433f8261159213bc22e88e680af085c00f85bb223642ac0a3834b0b4643a40c58175006a015c1ea814507ee16e466a82fd215e0bc436e836901ae1674460807d030e14dc103807a80fb42bc855805707aa16ec88d807d01de03cc103853702860c42077c587042a28dc50284d307c219c206bc215029228ea066c153140900d61088034812b0f7c0c84035806a02542c2801f0b7642ac42f8d33062603bc56381691585025600f80f5012a1acc01a834b003e03d42dd911b19aa085c30b90ae806b00d410b801f01ea08545204095803e16ec02b8035012a03344a48057003e20f443b87d901b20c4a066c09500ae007c2dd894900ae00d400f8a8715320c74563409580ae007c85540358652007e01a82e3003d00d601a82dd003d00d602b809902ca007c16e8211042a015c00f8035050e24cc41e88751022161c04a89cc806b007c16e805721a5007e01a801f01ea035a00fc035001e007c1a882ca806b007c39b83eb04160f3c17e8123006a06c42ef403585d6007c39b85bb019a049411384e301fa00d46e9412585ca015a091c415057643f40f3862f0c7243a40a28263069a04fc3598fdf20da0a9c87a40cd803e1cdc2dd830d019a3f8a00fc211003d01ee874818b0b723e740a281db051221b41d98743024a048a00fc2e500f6051406a80570b0e087c00f8a81192221d44088095153d007e02b807b028a035410f83c9001e0a8c1018a8d0b4a132c00f420384561bfc6488285063a080a151c07b028a035410f8057126a0c7402b88e8843f003c02b8a95154e24cc1df828504562bc45758e8d0b4a132c33f821f1581080e43582a315ce3a3455e407b80ae01ec1b882030ae224ea1d0c0b7173d087e17883e1043e159c05f4395900615f21c8c6670cc622021c5c1cd205d0de61f186ac86e3080c2fe429f853e1e1c149436b9a5612da115c22b06e20dac2c285a301ea12a426b8ad286e30dac2c285a311f10dae1af80f50b0e051469980d5154e2bac33f8095105e3ef41188ada86bf03d40f382bb1a660c4c0a280d5042e2b1c2c3867f012a20bc7de8231124d079e17581e68653085c56741e781ea16ec42f8d3301ea051406a8211062608440f38329081a085c2ab8ac68687085c5654329842e2b12189c217153109868038757062502160428260862323643904307805a195a17dc59b0e49030e2cd80c285f316243e542d78b520b5a14dc375097108c62d482308413162c10441358d7204d206cc3b701b10a1e3718144844f1334045420b874a089a103c1db050d050e0a1835e81eb0b9c02bc203019a081c105858700ae2c2457f8b0101ea449a128c433113d033610580570406026406682fb15fa2bdc2c3859b160205a42628b0910661d4431e860f15f20da42d0420b860e082c066805703e60e2c31c82f90cba324435c825110e221cc06f875110960a6a128c5a304a10c1e066805701320bac16542fb8406015c17d820b0e0d0bee02b820b05f6080c35e43038cba2d6217dc21505f6082c02b80990606080c4ed89ed02d2279217dc2fb00ae07ca181c20313c10bee10580cd0b760bec26c87370a96222c2cf84e7019e02d46c842fb819a16041058057013216ec34f83eb0e6e222c2da859f0e5e139c4dd80cf0dae364485885a70b7a))) (q (q (ReplayFast.packedGroup 6 0xbac020815707460e3c32e83af102e21cc42587290345055e02082eb05be0ebc083c7370195010612d82c700820bac16f8b190b660fa466b8041058e0b7c58c83e905d60b9408381570aea165c2d9910503b605c424b84930fbe21ea0b8c5c707d215d423a8819048a174c0b8415786b60fa48828a13180219cc06784d50cbe36341068aa70b8e07342a48ad11ae6303c0ab8bd0858f0b7c02082eb04b607fc509410780820b9416f825b16fd010616f82e5020e0bac39c847507d60194020864b0ba61c1412289ef16ee0b1c5ba817103fe2bd20b8c5970b620fac0ed85f519ae21b45a388e50931041e39c82eb05ca0b7c209810701fa1974382840f0b2e11d41f580650b6219e41228041000e377427d84e902e207fc84a8b1082e3197437f8a0d141627642c585ad1fba2104435849f0f91041e38281db220a16cc2fa83e919ae21e4830886d015605c423786730fbe165c083446f8cba366c22dc1e11c45103e32e87050ce6033c6cd8901081e2822209c59508ea2d1c33c84bb1081103e0ff8b0e87bf197432d8b7486b7284c05a8b7e8607387c72981b71da50bce497830315fd0b0632e8f81102d08be35b826081c70d6c0e281c11a25038633f82f3072e231c10e865d045e038407182c10e56186c7be4163886a058c1e7ccd52235058e1e783df02c6057688d8035a1d2051c0c5815d0ec61f9c01a86c90a9505761be815d05d9058e1b68163076d1036025873c881704a40e444018b12104a1f6c6d71241030e26f80c2834316c445e400f801e0682025c00f0095022e007808a87c7003c5a743df801e1dc21e7c00f1eed0efe00789248773003c54943b7801e28c21d7c00f14210e8e0078b7c8737003c58b4395801e2a921c7c00f18290df60078a3e86e3003c529435f801e2f7a1a8c00f18a90d0e0078c4c8657003c6334329801e2d9218fc00f190d0c760078cae8637003c64e4317801e322a189c00f16810c4600789ea85ff003c56642f7801e323a16bc00f18f10b460078c708597003c5c742b3801e2882156c00f184d0a9e0078c408547003c577429f801e2bca14dc00f15b10a2600789fe84c7003c5cc4261801e2f0212ec00f160d09660078bb684a3003c5d94241801e2e9a11cc00f177508c60078cac8457003c52d4227801e274a10fc00f14cd085e0078bec842b003c5744211801e2d7a105c00f16d908260078ca0840f003c64b4203801e260a0f8c00f1495079e0078c2e8347003c5fa4191801e2eb20c7d09d1ecd0416826810481e703cc4474105820a38920b9c6191f2d00862d880210b91008e0078c8f02e62fbc12f8b43004632342a3819082e731cc0b9884b081e320a0b9cc83001e218415a8c8f004632342a38acf0346003c63984c7191e008c646863d0a8e2b3c2a18c890b5e076c746814521d20fdc62780ed0a7e14d41b790fd0f2a171c2e284fb053614e48808c2908ca189c0a78ec71c260c5c18f82e70d0d008e0078c73191e008c5a181db0b66097c5f7817318f6320c21985a90cfe1e9c40387f31f66063c20d8c890b2a0514874817505ae060629386d709d20e543ca4173801e323c0118b4309be097c5f785b318e618f41fb8061190610cc263867f1e0a3c2480a8fa90ba644020adcce703d1008e0078c73191e064431e85491912320c21984c702e631ec26f802318521d3433b81571c2e3c9478590371fb5008e00781e7191e0644641817318f6137c63984c7086618f42a48c890a42008c0ad86a3039a07447828e0b205e13fc31f909d1e15056e7208e2b1c91008e00781911906008c410875318e610cc2638c8f0c7a05cc63d84df03e2116c03f81e70832165c2d5852102ea06040f682f506fa08c425881d90cfe11740ad8bef092609640604023801e31cc2198c8f0a92322427585ab0a42054c292817503021b5c01141f1801e31cc2198c8f0a92322427585ab0a421fbc3f888090c42054c29286d502ea060436b80231851079e0078c8f032215246448c731906163421984eb0b5614840c787ef0fe2202431081530a4a14040ba81810dae008c3a64173801e323c2a48c8909d631cc20d8589031e05cc3f841d58b5a0a7a0d1c1fd168506460fe8ace831f131c12841738ff218840f8416984be20620b2c3f500c9058e00782131899057600782e5118643a40c78145027e0f4411c810304821cf40ae871105b641d20aec2ad0b7205141e882390712061c3f3832b074641bc24282b301561c4c17b41538b5213ac2198526827f051c461403988be00e43c6413181ca238208fcbf904be2d42062c00f018a04fc08f804b187a32c41b98f9510ee1f6410088f316d234cc608411f827e031414881530b62058c42687350976137c2a4815d02623a1433c816507be2d7408f8b5482cb0e6c23987d68263080409881f282c7057409a816482bb0804593413f801e031409f804b022a003c025815d026a14320aec00f05fd04fe0628291027e054e2a9825f21d206940c5815306360f5a0a9c14507ee076c1d9877d0a2904fe062813f06e6152409a815309be213410081f301ea2d9c1f68e6482a70dcc10081f30c7a050c36a880b0971050e5a9811f16b504d61b988cd0cba04d40f0892c827f16c41dc85490286137c4268201164a2c7c59580f502ba18f432e83ad10e221cc09f8b1a828715241008b21164a) (ReplayFast.packedGroup 6 0x23c1078085028a24c410a408f85ce0bac02581150459003e69982e70746025c007808f041e17841ca82a106da0d7a047cd33001e0efc150808e84670f74142836111e508b610783b882b3164c05e815883a716a40e941b59ca635840da8e1e8437084433f839a840f07f41078ff10cfe2c2a101c1fd041e2ce20f5c07b03e5079e28c911483a71b7418041c7873e35f20c0c1810ae61aa420b41598cb6056489341a38402082a0c1c6972016211a0c0c5730302114c2228d46830334ec2268ede82a7172c3cf819282a303143a641258b6612f40a884e0823f1ce420f40e18b32242a060c5991205025e175804b05ee0144107829e811f083c1ca405b80b6020a028c051010b003c699828a80a3221c2a9825f0b660b9c1fb814521d2049403980ed0316021404780970b2e137c060854919ea0734070849509260144230860c81c304cc21389430501025e0a280ed028e097c2d98549012e17143084097a1d2062c0a283f703b6025c2b18794812f076c7a786a503a501ee173807b05d6047c63580970072154c62183e1024a31cc33f814501aa2e7484987ad1ea6205a04bc07b00720bac08f8c6b0cfe051407680d50b660fdc7ce90e904be0384639818102a6153c1738b9d0cba205c470886b10e60f847af87a51096310c16188c70d22066430c8243045a18ec0618245012e410c1404153823e01ec17580e118e631ac0a280d500723a3462183e111c2054a0c0c07b05d6047c0708c73007231ac33f8c690982210c0a9c2e717390386874873521fa14fc070411f824a047c107807b00720f741758153030240ac56d8de315a9060603d81530776047c01c83dd028a03540a381810cfe060c62b82e7175e23b4441418387ba068c2c581830d6e13dc62941a387ba23841738baa83070f741d688e105ce2e520c0cc51193232541d68c9282a70eec08f820f00f600e41ee90e902ea051406a82eb0a92150c55c902b15ae2b4c56d88830dba19fc2c987d10faa35e480287510d1a1bea08fc20f00f600e41ee814501aa154c5698adb05ce238454440e1828a0fdc12f85b303b616643c9884d0e6a1d7c26f88190a9e200c322891e80f701ec69981a280f7012c0708209023e01ec103411f809608241e480e106a20f8437f82d105ce064414285e1102e21ac7af87c7066e16e4680848881c30cd41018209023e079c35c83c31f2a21ac43888731ebe1dd43dc87510f4a212c7468207063619fc2d48cd5028a43a414d80d502ea0dd40a68301062a071c7fb86fd0db617dc1cb839301c208d4164411f85420a6c10782eb05a101ee0a280d506a20f8447082e9032100e603d8739007201ec2ca85f50b6604842e4403980f6097c0c0818313360ba41ef803918062fec10d8b78807300e403d818313360ba412f818102a6022c882811f03d6233c5fe41eb8982117c0a786b7114a104420d8b72823f097c0f5811f16ee053c43e403984be06040c1899b00f60ba41ef81530116148428d803904662f2a01cc18104be060c4cd807b05d20f7c0a9808b0a3617d406a85a909d614842c586ff06b611d433c803886d711d41ce892086b72f24119c4751242140c1ce41838e7201ea0c0c07b02a2054c12f8c0f154e16340a7873904be01ec0a88c0913360ba46008b7f0982117c1e280bd0cbe08ca0a8c5f50b66048425e407b82a201ec12f85b3028a43a403c817506b6083c5f48be717d616545f1863d098e10cc0c185a901aa076c5f2845f0962201c7d981810a59060e2d990e9028a0fdc0ed84df03050d6e0a890e900f205141fb807b02a6097c2d981db01162a8c5508a9f09be2a6c31e84c70866060e7828fa921423d9c31f8601092a15b4022905e82a301ec0a98151041e097c03d854317d1054612f8543154101ee1ad815102a60dac0a883f702a6097c2d981db1d1a060c1c78aa7152e2a6c1b684210d6e01ea1c7c20f02a10dae12f820f15450d6e29084f902a6153a17cc20f011505460a884f902a60b1e746854e82a30544011825f17a6054c54c836f0cd218f45f1415182a20f4c39a825f0b32054c54c899b0e3e1c745f28be70ca61abc22f8be308360be428487fa82a3097c5e985b303b62f141fb81510046060e2cc8735037905460a9825f02a22a620a9c25f02a6060c2a48bf08307054c12f812517ee097c30887390306054c2a98be3075a2f520c1c153028e097c5f94153824a051c2a9825f058e054c0c1859709be2d1c2a4840106b62fac5ee8c1307b61b4a1adc43317ce2f641d68c088307097c0f5811f08662ff20a9c2c721d205d40a280d5028e097c0f5818313361524069811f17fa2fec33c84c70b520dac0a94183858e097c8748125028e01e42a987390a92060c2638be717b2301460483ad1805060e2a9825f03062fac5fe8bdd09be0db40e88eba8307062c443855304be0d6c26f80c10306361c0f08e0a86b72f5c6008be5075a2fea163c12504be0b1c1ad8549181d0d6e16384d108ce43a412f8125028e01e42a985b30cb618441ad838f0a921006605843318050e3e2e38f0686b70fdc320869b0f2a3d3c44a866c858f097c0a3814501aa43a40ba84d1024a0b1c32d841b0aa6184439c835b17d62f9c35b84eb08be10021adc65b0b1229cc43987fd19fe2f641d68c04858f304c6758c0882e307fc12e41579f023f72020c2df05ca)) (q (ReplayFast.packedGroup 6 0xe5e1098b3a8727084c59e402788aa009a040c081004d0e3e20e802686fb136c013437188a6009a1b0c451004d0d7e227802686b7113401343518896009a1a2c449004d0cde223802684871114013422d88ae009a0fac22d03e905360a688c2818b0fe406240f381e6264202fc05f0485086e10d891c864b008c520431b8c0a40e2060c0c1044d03860708226807300e40074315928e089a188c21b21bd0c3e06e86d086030d2c12d80de85af12dc2af84b285ab1e24149416b87921bfc671881680370c3c00d816a822f045c6e5810b1aa1045e08b8d08802f1c7c00b871885a319ac1a58e6f01bd0b0e1008a3a8577080451c42b383fe2ce2153c0cb01210a860c0854308510a6e04585490ca90a2e327857c816f13240134035820600d401380b70206033c33983e309ce136c6c64289a0e2083c0fe89de834f01ac7bc8db5034d040631e8026811f023c013401b80360054080426d89a2009a11ec4f30a3d089e025803484370a2c2cc8034842310cc01342098e6e0a9a047c08f0ade34a42268eb083e3224444b41818302009a01ac091006a041c7ff403583e207cc0488213006907ce083809083e3414488d41eb8836009a0f3c52d0aba14aa0adc7a30ef2056a03dc04b0416084410d884100cb131c013c02703d6019463983c905a207cc874817500f619d466a8147044e31bc36e854918da1104275886b101214a42d48c6a80cb07ac01382d10b621cd42cc83ab00ca31a40f984890b9243a406990fd01aa200c25d81750cf21b5c29f8c6b0afa31bc22f85a909d212d4695852880cb07ac01382d100ca152439a85b1117a19d2032c1eb004e31ac1688735061a2e742cc85b118da22f42e48a35076212ec05a894700ca1cc460f86d70cf209b43bb81f30cea11a48838cd101aa05d48028c6e81f303e482f407d8a1615b2013c20903e601ec0f381f3020a037c882817512421b5c0138739004212ec03e84750cf217d406a820d148a40144358a4d1f2a285c281903306d501f60f98105004e022c56d81f110d63e542178fdd102e2ab4357865300fa2a220f8c02715a6009c0f981051392079c06f85f501aa44140ba84cf124211d436b86792009079e0f9802703ce0a6c106807b03e1079e0f983e90b6e233c88341918456022a074c7391b0101f60f389870249009e013848d03e5009e104823d004e0824113854912421b5c12d82fd0bae0da40f9828902922d2464d402783e608240c881b107d211642a991050bea15247368289044e05d40c58c2d186219dc2eb86dd0b1a13ac2178f4b08ea01844358871205a0a340748f1f1012204c3678d6d1d5e18947c18501004e16a403e420983220bac06581f083231cdc10481f30e720642144c07b01bd06461e4819100f6197440b809110e602d43d28b4500810646172819084131ce410441eb83d60fe433a81f300f60a240f98553044e051c1fc834b04260a8452683ad0a92291a150c553044e0fdc4a38549142e0524523428983d6084c0f841e78b2e44141f48767039a079c16e857509310a1e299854e83bb07f459f41ab8b620f441fb807121d20a8442a81ab03ba21e211ec55303e5089e0f582268457165c26f8b46844f0d445138f71188607cc2fa820d1572123423a892105a61022092c3e90b66076c2cb8739206606f2082c5b303b6166488284590b9a1cec2e4810508f2049210fc543085505c61fa8e2c82db010410b800f04020e6a0a6c2e502e103c639b820a8123024488d8fe301e20b5410f40f18122446c188804105ca0a2440b886b1ebe2054115409180320244054c3cf0869024600c8435012200641db814701f61b74874818b02ea05141fb85b906fa0f6c0b181db01521e5487e873d01e21f443ea87bd0ea236cc1a282b305de0f4c1d98f9f20c6367c1d440a9876e051c07d86dd21d2062c0a283f70b720df41ed81631e9e02a410f873d0bc2034c144862f0d9e1bb435082c3047a0aca054c3b7028e03ec36e90e902ea05141fb837d07b6076c07887d10faa1ef43a88db3068a0acc17783d3076602a483190dd090903c61be83b707b60eec4418e83075e0b6c1444091803216e41fb8cf50869006600c8091043e0b7c00c83cb03b603c479d83b681e3051406a83af07c20b9414488e10455006600c8227056605341ba816d043e164c7ca86b91fee21ac45f839707263d7c0a283b701aa03c41d78b490dae1e5433c82c482db006411382b3029a16e415d8737064a0dc40b6822b09c6130470c40198032087c1438737082a029c25240198b723da41db848d01f60fa416b82b3079601041f082e5056a0f2437f81db051206941428019102d0b5e36e83690f4101c6874807102890b261e083bb055902de08180b684bf084c16b425183fe082a05bc0b704be0942078c2b5008203c466a84348587164c47742a5810a0b6c12042a187de1d740fc8199075104fe09f8ffe852306e4689428b8b32012a12fc0b5017a0dc2121c61f054908d60d98dfe845b06fc0dc8dea83eb34540d98d1c822b02d41d041058b8614e204bc67702da0412047ceb31d7611246964085810a003c21a4085801e0a440a2905d001e051c8748cd50f2a058c44a81d1001e0df400f84cf05a213947d281f4801f051400782eb003e03541758d33001e085c33f809705ce09042aa84c705a1003e04b800f07ba) (ReplayFast.packedGroup 6 0x1e408c82ae801b0494079808b001e165c2dc83f7001a1c6c7d189430846150c00c807d092a12642e390330ae901f687481450b720fdc7ce859703b60114052905f047a009403e80c70b8e15da006c00f0116051400685c7034500360078543003204942dc808b073201840a290e901e6165c0ed800d03021094285857d08c605cc3ee838d02023b1a006c5b9011605141fb8f9d1f3220a489082b1001a109417d910f05b61822092c0f3001e16e41fb808b1cf61a8c7ce8125003a05140768d330456137c0c08425111e01cc1c682e7066104962cb871b1f523e8c85080c3027208f2079c08b001e165c2dc83f701e63e7412381250e363ea485080c31ece08f2092c10101e6003c123814501da022c1fb8e7b0d4600e426f812501b2007408d82e7030210944478d8b00ca2b1c546894107ba1782079c1db0b72022c007859701e615f427984f10a860fdc190850f0a163e74874814500c2235c0b385c721fa034c1d8834d0bda08fc2f54167a21e066408740f38116003c2cb83f70af2118c0b380f308461b2c3e6851e82c3356c1a28f0e81e7022c007854302ce06ac230866f08c625f41fb85b9128603240ed80f31056058481f847f073204046c541618a2e1dac0b0416788c2118c2bc85430b2e10940b3851f0d961b0c4be85ed0a0e1762092c08b00323a34092409f82021bf2007c0d9001e024404f82df05ca08520ccc71b1f32060206ccaeb01b227540cc8ab501160a7c2cb84cf033e04040e18aed0cee1aec0f98b471e4a2b3c1b9827b1d9907ce2e3889a8387067c2a1829e833f036400c81f3159d03660cc8ab501160a7c1158d3300462bac553814507ba036433f80d50fa23d7c84982e715290666045829f0b720fdc15182d715e20b744ea8d331cf6070c5758aa7033e01e40cc82c70cfe030c38d82450422040478942dd85ae0064567810303e50b5e14f808b0a5e070c16b89d483872b0414f82a3152a0f14045822b1a66008c5758aa711c60514441867f03850a8e15182e713a90a8e14f82a30a5e022c16bc12504262b3a151c019159e0b9c3e741f38032022c21a87cf028a1cd40d1c0d305a60ec20c8c0470033068c0458597003212ec5a3401980320a8c0d184750cf2210200cc1a30322006488281f2832306440d142a38346022c11581a3003244141d789bf03fe29a20f9c25b0ab1068e0d181f3053e0b7c1758215872a08541dc86e7012107ce02581f28347006417390e91fc500660d182a3003208520d1c1a3011608ac18041a3832200644e681a305ae2a3416e85f501161ce41d842d7820a2bac40b80b5020a2bac32e83c910e61e945a282df153d068e00c8191139a07fc53b40eb835221541f482eb0b6621e200cc0190e72154200cc17500ca084400c81a901d601940458f0f0aa2137c1d7850303460c3c6c481e11c21006617582d70196006216bc5f501aa11d449086790dae0b5c69581e6876316c42cb81db07ee266c06990fd0c5e41ac2be86a70a66418434d843d0a16335c24c43af85ca011a1d5c2850e9d0e661be806513990e5e2e38d60872335041218d4c86f33bbc78683451ab10ca66a582431aad0c4e44a8fa482c305940b08228861b0844174c1ff072d0aee15d89e485c716bc27742b38012442212fc2e307f2097c17382b284bf083c045825f0a92083c045825f0aa6084c1fc82e9145229441d6839885d30b9c171425f85c60fe4173825f01210b8e171821313f10b8e107808b0402014457f42d5820201947a642cf82021a4214ac2d5102908ce0a780868347037487084fc8287068c59e814305ca2c0a0a1c13513ce08cc0a18b670dce2d6a0a1c1a302862cf2119c1a300822cf20d1c1350426279a0a1c25b065104d614a8b0303462c9419481351626050c39a873916ce2cf432e83730465050e19485b1052a2c0c0d188bd16a6197c0a18b3d04b603d433b8e7682870a54581865f026a2c4c0d18b2506e602f43304135852a2c0c0d18b250652050c39a873916ce04d459e4143865216c40d18b25052a2c0c17188bd02862cf214ac32905d22cf40d1820f074229e20d1c1a305ce2c0a0d1c1a316ce1974080815700ca2d6a0d1c2eb167a0f4c19481a312222c4a0d1c2e716060f4c19485990b621cd42b4871f1662194c1b68661017a22f45a9416d80ca024e10881011e09021e049844080f7003c175804b00f6068c011407b85c205b417382eb010e003c03d8313102e21ac7af8815003d01ee17382e105d6021c007820100f5021e0078086823b024439a83ab06020a5451b830d13ea047416789110ad2277c5028a2506f228e208ec295146e02441d5830107221cd42cc84f90b620e7c1e9875f0e2e1cbc50a811d1d0e19e438686d5095602bc407884d09323ef425d8a3908ba16a410884ae852b02441d58301075e0f4c1ea8a15052a27d21d7c09107560c043c989110ad20fdc5028a2513be1d643c043ab81221cd42a3889b20390ea60fe808a8723024439a85990b621c64070871d142a0e7c1ea872f13ea0ea41a5841f072228942fd8a36875302442cc87350e3a0f544fa85b1073e1cbc0708a150e321c340a480bd144a179c51b43a38d5e1aec35b8a1501c20c921d0c54701890e764758fa48727144c39842c387260b0c4f3439383fe0e4a159c04904260aca1cdc1ff040242d202bc0570045)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c5d040af85d60b9c081832500f6110439f8ba3173e091406140ad8206004c1bb82eb064a0b9c1e3865d015a211c7a987090de21bd40e28d5e815b19e434886f3048a0002011c02305d6040c04a8087064a004417582e715f61974080815700ca2cea04ac1fd0025008e03d8599002614840d8801105d61cd40118177012a3bf405681ad1fe2054c080839d04223c62056c7dd071a03c2011c07b0e6a16c4043801105d60b9c57d88bd01de2ce40808b3b017a164401140958a42004c0d8854e810f083c00940338d920382011c4c10226213c34c4013806602cc1c482e100f6004c26f884d0022152405681430a8e0bac1738ba90046021c04a8b0916d62d8458c85a909d619fc14282d5108a214442487d911062cd2043c0af16022d74588808703c20eaa057c065015e2bd42208f5505a9008e00882eb05ce2bec59d8b0b0046019409d40b380f6004c26f8033109a00442a480ad0286151c17583a1163a2cfc2f98022815b080403d8033015a01942a4801309be0bac17380b307ca039433f884d00462ea44708ba30202060a059c07b015a004c26f884d00ca0bac173802305c22dc4057c101058102b6100807b0066151c1758c7f05d60b845f3807b0026137c426807b0066040417580230136004c26f82e717420f942d5865d050a205c0b583ab10d621cc11180af017602cc3c18f5f109604ac34880d50cfa40840f782bf02fa05fc14e403385c20bac008803314e20b9c543807b0026137c54c83e5109a008c0988ac680670804008803307ba02b2019c0330dae0b9c0088a6900f602e439a8a7f0cba16c440b85e110e60db4379884b14de048c348403385ce0044534807b01721cd453f865d11660b8453583dd102e0a3c1d585e110e221cc01987511096040437b86910d6a1ac421d867d0cf6173a05cc07b0342004a056c2e114d5013e027824306b6350a027cd4f06e23b9a012c04f1e16355c1a28eec8027004c03d808b01360e0c062854921aa0344012818104ce16c486383f10716250a012c0d1070601ec2a490d501360b9c09381210b8e170c01280ad01b205a2012c07b0b86171c2df812701a20e0c2a490d50136151c0ca81cd031a02e486781df004902e6173807b02d23eec06080e30436191c19f40ad8706435403d809b03b2054412b8255017205a47dd821b0c8e1924056415185ce0a0419380c102d1034603d85470706072c35185cb06b9031603d808b0a8e031403d808b002605440d686e50b6212442a4809b0a8e0b8406885c302a617c465d80170852015c0a040d180f6022c0098151035a15241c1809b109a03440b6829b069e07641aa828082a301ec045809b0a8e0bac39a830502a2015c2a485c70cee1d340688f2d1aca0a6c1168f3882db026c03d85490e8203420a8c0c50115049679183711ab9046e1b080271aa503b608d80ee81b3038c0cc401380f6022c2a4854700260b8403d82e7109a1cd40b640138116004c03d85470a9209ec1c4810101d900e63cf85110e65004e092808b002600e2068c67705ce19cc17580570e9a0342009c01302a601ea009c07b01360b9c2e3801280730494045809b05c201ec00882e70a92036401c859902a2038c0b68181033323ac31f416d8b3216fc0b6839f074a06f20b6c59901c61c7c6bb869b1c5e1b04376819282a31cd403d40398022022c03d81250136152406c82e702da060418981690b8200e404d8181031e0bac13882e70ce6068c39983a702a206620d1c09b03020b840cfccbb202906660278f2c82db0044045807b024a026c2a480d90b8e05a61738673002200e40a0cd691e3a0d1477f41258116151c03d411b82362f945cf829518e9046e32f8b7103aa2e82077c0ef15f503b606282eb05ce19cc0a8867700ae3ce2071c5dd0ba23dec00b40d19df635941b88f2c802723dc7e988d50026034206cc42b0e820ada028c00321da00ec69c404f809e3b8c1ad8d3e809f0dc4194403980ae0804179401182020044028807b06ae213401c83dd05ce0eec02780e301b22ee41bb867f00ca1ed41fe40e3809e00442c9820f002201ec1ab8051109a00e41ee82e7001a2a3c1638367132d013e008807b06ae01440a280d5109a00e4175820f001a036416383dd0bc223844a0401186ae004200ecd311d960d6c75f401185d601ec426802305ce051407690e907ee00742d981db00a2018408d801111f6013c3fa84c30282153c2ca81250afa05a421682d901c619745d2816d1741038e7ee819f01c621c433c83630ea21e5436b811882d3174c2118464809f01ec2d983f7023623ec02882eb109a008c0a280ed21d2076c02781990baa174c1ec8465226205a2027c04f00f616cc1fb88fb00a243a400e807105d634cc17384250a9e0b1c29f88390e660a0433c8363033e19745d181010cd1067e7ee887310960b3a0ccc01d00f60184008814501da213487483f700e20bac2d981db05ce19cc02b808b054210a407188db0b2a142c1bd830b07ae0a2a008c04d0021046e03d806105d62134011811b07ee00742d981810c761c6c24a805702ae01941368c7480af0bac173805682e705cc0df81b31a3505ce1488de882cf0e4c3974139843e3f0a09ac1fd026902a603d80a88233040437d40f38422079a078c1a91c69031e7638eb3066e3aea03ec0cb04ba010447e80f080f3) (ReplayFast.packedGroup 6 0x162c04881fd137e39c414c89f0810f0244746848d079227cc4df836f07da086203dc09100ce150c07d406780ce27d403d89f10796148404885b107d61ce423a808703b617d47cf8166810f019c4fa809100f627c473889bf010b07f44eb40718006250a033cfb100e202440338a010aa627cc1d6808680cf019c4f8820113ae0fdc18a4067841e26fc03d89f50122019c4f98149010d01ee048807b137e02145008f9510e2204c36a80878a9227ea042c25b012101ee048807b04b6280203dc37500f6018c048407b81221abc35c90f31401019e0338071841e26fa033c0910aa63ec2031c32d1241017e05a809080b70a2404540559da63ae419b8ec480a7335418c40518e720ce2025c6b713d901160428240807b189c016c0030c7d006e0ff82f28007099c0228607003600b4001827b0c0a180430185d100963b247758f2d1d4200ec21d878b01fe00f421f83331aa637347f3805f0e46000201ec01b005a1804025860504fa00f2025c045005a09ec00d86070c0a180c0258cbb0e460ad4028805500a6021a02aceb31d7609f402d405384fa01ec1bc878b067a188c1254051809632ec15a80450e46181c00d802d000609ec30286030ba217bc21f83331c563f447f580510a42014c05280630f2e1e6c3ce8fe10fd242dc11b80551d9a38cc76786230d3a0d043704063849209343118ecf06763932025c607003600b4001827b0c0a180c2e885ef009610fc1998feb00a2018c033805f1b7e373c89c8da480cf3a4c75185cb0131017e02f8d551d963f9c2e58f3080c71e5c7f082370f3a42dc02a8ecd1d263b2c6df8e330c860af403185cb1d9d01561848d5700aa3742025c607003609ec302860300961e5c7f0827d00f5012e13d801b0c0a09f4025806700e1012e0258d2280cf019c6a28f0900b23f9c30f835306f21dbc19a80ad1c81019e033882704d2023419a8379112a14fc68c83451c7102b629f8894814b3a4c75180998de23a92022c011003600b430282a7008a09ac864809582c23bc2022c02d04f6006c0224087809609f4691407b80060144012843b00e33acc75d805b868a34b2022c6070006181430185ef1de23a9c87f803b046e1e2c07f801d008a32ec15a81850b963c3a022c22901a63ccc07e805f1ba500b613e8267002213942e385d104f6004427284e10b2e01c430386050c02180c0228333012a02040168d431a9e34d46908d27007610ec3c580ff104e061404c8d1c805b01ec75c8e731dce00b421d81c500b61e4203dc0ad005e0d1402c8ec51cfa10ec0e28f5c808b09ec30386050c0601ec0228081810e35b2022c045014a3ae47398dc3005a0202052c02f068a37247628e7d010310ec8248054808b350c6a78d351a423434693803b08760114040407b802213942e5801c80e301ec052807104fa099c693810b1b75029608184e50b8e09f405285d1066601ec13380ad9d3a0d1469340a580f6181403882671d3101ee08184e50b8e01ea04cc2b510cd025605580a50931021e78083451e3d020669a8d6b1ada350c690805f007644ba03dc27d010e040c272801d09c2165c88e85cb00f6180430186070c0a17bc04a82d1112a0cd42488cbb056a0b4c8198081061a353a040c0810216016412487971fc202641a28dc1087636aa04ccdad1b8e0c2418340958206025427240878206139403d8087012b151c0f99070810f040c272801d223a021c2e5827b112a124465d827d05a634d408583451b79021e13d86051d7101ee23a82df197501c6081886880c3022c26f89bc808b1e2c07f804480b742dc02d405780ce10e201ec03d1dd5012e74b83451d3501160c282b5197500f678383451aa5008e35c81d6803b064c0b28cba80370044032826d06fa293c1be80910036019425d86050c02180c2e8856b0ada1254087845d0af6007451c83bd00460e6401e820513c900f6038814500c243a47cc8045004a417c35b8a568047024438285490a8e3fd452b80df0d6e0264012828d13c900761be84bb1146024200dc06506fa006c048804b0461006e032826d06fa12ec30286010c061744008801b0ad615b408784950af6118c52e81870622032487080f9143600f47e88a570d76009200dc6010c062954009c7350691004600880130046006c175820f03b9006e03d854305c2025400d827b00ae09f400981b1003a14f40f2904f1fb50076175827b04fa025400980110362081c0cf801c80af004c00882e700f6137c2e385c3095a036404380571dad021e10282f31dad006e043807b0a860b8405680af00fe04042d78013036202cc05c90590162006c27a848b0e81006e00981b10022006c09540b9837e06e47098de706b614f470640b380fe060429e81b91c920dc471d40af80f6137c175810100260044101807b09be12ec00981b100220bac17381b9026a3fc410380ed03d61624349884f076902b608080ad05d6040404a80130362004405980af1d8d02ce13c82eb020235440328013036200447f840af80ca3fc2056c07b02520e5a04ac01300220bac173837706ea0b8404a8b1d17062f1461081bb0529025600983770046004417581dd015a004c1b7837705d6004404a8b2c815b0fc417a82e100260ddc1b1801105d60b9c08186eb10760c541ac8db9064a099412a826702ea06740568afb16e20f24057886b0f06)) (q (ReplayFast.packedGroup 6 0x380209dce0d0486381209cc4790bb504d67818f21068a35ba098c37907220dc41ad8ee482573c641168d4e825302340a04127814a02cc82241239e220d146ae4121820236540f08e1e823f047c78c8ee7004e353a08fc11f066e0d7c6a1400f8422003a08fcd61068a3be2089ce3f0486393a03fc07f11be08b40da40f991fe03e2088ce45048638f2082c1051c25043e1a88e3a820f024c081407583b635c40fc807511aa0fcc0fd812c820b382c19b8e02808f0a24023410385d20aea00dc01b169503fe315802c8097012c01784cf18e9012e26a84c11471005e1cd804b0585003e00b800e8027004c00740f98272003a028c051001d0186030800e803b007400740f19f76003a077c349001d03b6171800e81d703ac00740e98762003a073c4ed001d03960d3800e81c7087c00740e182a6003a06dce31001d036608f800e81af0dac00740218042003a068c193001d032e490800e8193441400740c5a1e6003a061d117001d03067fa800e817f39c400740bd968e003a05dc25b001d02e623a800e816f16bc00740b58b82003a059c5bf001d02be2a1800e815b152400740a98a8e003a052c595001d028e39a800e813316cc00740958e72003a048c5c9001d02362e3800e810f170c00740838b32003a03ec597001d019e2d8800e80c705c4007405f801e16c41fa807080a71a046db4045808a014c6ac83611abd014e01383711e4d011677b8d41045a3bba020ce391c820cdc724403586fa09b4017401f83663852007c00f00220242007c03520e600d400f820d01961cdc0074035803e00d466a82e500c500d602f8035003e0b94020804506d2017c065801f05ca0b7c020840508060ffc01a82fd020607fc029807d016a23f40ed85b9028a020c1188cd706fe19fc6c2405f820e007a029c01f01960b9401a810304c2098c12c814d06d21234874866b02ea074a022c32b11fa098a00fc2130206007c10b82a52235007e081911b07ee084c00f80cb0e7a014c02f859d042601141ea834307c200d417881db056a0bf410682ff0592040c26780db0cfe020c03386950ca61c8429b906d05060b1405f87b30ace1584154406780a6084c081816301960d0c1f0803505e221143de8103027e43a43ad866a80bf084c1a18035063e052409f8316806b084c106810300ce00d40ae82fe806b083401a805f0e0a040c0078fe2806b019c02f870502060b9401a81ff00820ad447e825d07d215d40438653011a21cc21786af028a1f9c117908b20ce08e2046c75305ca07fc020805f11fa09740658103091a19ac12c80db0cfe02da043c06705ca07fc020805f11fa0974029826307c2032c081848d0cd60fa40ed82b507920f2c37f8fdd10d621cc7af87bd1096051487481a5076603540ba82ef0dba0d1c3e382b90d2a133c12c406780be084c15682e5059623f4020405f84260834065810303fe021c11382f700ce0a7c12883cb05ca0e1c01a81db07d21234130805f0cd601041e282b507c20a142ba81450b72069406a83b305de1b7404680950e8a156c190815a812b0b940208227012a0982046c041056a0cd403983e105ca089c130848d070e0c7404680958f5a0874118408d8b1a0a141f083c5066a1de43d1815b0e8a07a45a287bb0ace1c04381814b02aa196466c80a30441021e10980cb04120ab2041c18b07f5019e10580530655016668e81bb1a69013e03a8fd48093151c029841f0092013c17584e48093107c2a380590092065c13288b080c707fc03e4059870202a2024c54700a60124027c40d223501262a382e50092065c0278d7505020d7428e853b0301013e02982530022024407e8101022d012601e883a8007000c7d24033809e0252011c375004500be01789e3006628640248a37012239c41d4404987f200bc0244033805e278c0198201146d00ce019808b005e07f44f14033812200cc2a48a50806702440198a291cea29541e1844110e2204c36a811f01f500ce0488547029203ea017c059143200cc0458091005e28dc0828a5506ea1ae40314059812200bc0748a36806700bc0418a36805f024401783f7012201644fc848f14aa43a40ba80331432083c0458cd106023e543e28db280670fdc048805913f2123c52a820f011633440198087060101661fb805914320c5403382f8806700cc52a80670106097c51b4087875a2942041c0911112019c4fc83f719a2154c5148301079a39c4028854914320d8c11d8a5080cf02441fb8cd10aa628a41808067146e39c42a48a1902922942033c09114aa154c51483db06da178202cc0590122019c52a820f0bc2022c1b285531451019e444809080b302441ed802f9452154c17c40179a9e005c787804f045a3c6430290a11f4a189c0c940178a92353c2df8011002e3b9c06b80670222362200bc5c30a9206c4013802f010e3c6476280031f4a18fc79085dd0c5a3a7402c8fe70f2e1e747f090b7010604446c4827101ce39f400b843b213a3c7a043c02704f63c62042c1c5038206ec6a78e110392391a033c1011e32035c30581331cfa362478e829700ce071c4bc873080f701c400183f51f4a067c396406780f627d404389bf00ce021407d408780f6083c4fa40858402051c4eb407b8122019c07d807b1402151c4df8105010901ee03380fb00f627ec04389d70122023408f89f2811b) (ReplayFast.packedGroup 6 0x479480331fda38648928f0f00063cdc850862d21f63a9a000c001008200ce07f80328083003c0208011073101067f681f480030dc400780b10002022c3f6807e80030dc4058802b0016038467b802b016e02bc29d8531091604cc7a082d91b2a3a3c86480011d5617e414b88988033006c00c400b8016394c02b8e4f016601ea005c0571c9e01ac0088ccf001e02cc0058e47066e0d7c71f8d1d218a010c24088e508fe01a472d80ef008e184c072838521ed002e00780571c9e0044667804d088601bc2358e631cb2002c0618139008101ae02b81091c9d015e02b8e3f00d601cc723835b1a3a431472d827f000638d43788e5c80e701ac02b91251c7d01ae02b8e3f1ca608b41a88d1d1c8e43141278e5b0dde397202bc057083212ec050876d01f1015e1b88d1c809b347466780271c7e013408881f5024501360078029004e38fa020c6891cad005633c80b9008d0026008800f008d001e0048007001e00640468011023e09e402a8085038206ec00a840b0202394a00ace09066e387a004c0070022003c023808d0022051481980e909c1001e0c0805700d6010400481bb000d00260c08057001e00440268009002a19ac00c83990126043a02bc011001e060488f807321d2015a039c00f0a9e00440c08f99009a447c04e80dd00e6022c24a910f0e220032039c181021a001e13c800680af0044007805d032101360078020808b0d2c06280de807b09a47f98056806b03b41344017a09e447a007c011002e028c01a80170106003c0488099008900d600b80258146014200bc017015a02a403b8025006a00f400190f90f2a06ba01ac017006a023405480ad0112074403b8011004a04cc140804d028a0112026c2cd00e603da012c017006a023404481d1015a013400180ff031e04c404786f10049013600b8035011a02240264077806a023405a8cd507e201c40088044806b00d4008800f89c200d405980870022005c04480ad017e11dc0608077001e076c66a81050afa0c8c7e340c1815a02fc0998051002e07440448280817f014405f8089023d00d601a80bf011202b406086550065030605f8089005502fe3518017817e00b407f80ad00a2017c87480a3011a42740088089015a02a400d834b01fa040c03282111e1637146a2810b002d02fe05f8011011243a400740bf802243a40224089839e026a022c01b015a0b0c054834b0202040c05f80651cc6072c46a80c10d4601147248d511d3e045c774838f0111003e046801b01520d2c08180e1001d026e04d80a91cc6029c04690e900360d2c13e801b017f041c0328102814f026c0548e6321d202a400d834b0236040478c8051800600f4068403580fa019c048401b85be02a400d8cd501ad006e05d80f500220b7c05680a900ce025405c80cb017e014433b80e5074a0f3401a8087003641ac06b80a70afa1dcc35280c7027a076200dc67300363d1a01ac09100fa00d4339801b1e5903d616f83810152035a072d04d03fe03d200ac0991af602740fb801501c9049605785e48237084408140458152030402241139e423cdc1ad8d6e821f27340cd8ac680bb01040d9805c8163350c1168ef8805302c40144085810a3b12071c16f2241028672783611ca5010602080e3014238da086c1c100b901a60218068820b0b344c640f98226391a071c3610486390a063c265026e41da050c10f0081017609d8104809b1a8c0c040459c561444022402b809a04ac015835b1ac101367948f0f06be356a015c3510255001e063800704860d8475e40079d6a0d447584001800e00040158d491aa60d446ae402b805608b41ad8f1080573c8c1af8f06800f0004008802b00ba03e4270800700520284241804d02023c42026c35f03c2364a014c08701661fb4026851908ee23942be85d5005204f4054843c8143386c1af8e0e80bb00040948fed011a116c6d3808d1b3500ae0468d688053013486c4001800203fc014808d1ad2009c0468f3c805303fc000811b0249000602e81010142038c0a190c91d52001c06086a30b9639440008341044a1e5c3cd8fe1214a00ac29080b70a6202bc797848b0266386c6c98e8b0dbe00a42f785d1046e3f4417e816e8057172c00090c91d521a8c72882250f3a42dc00381111e46049c46a85191baa386c086802a82874494071c10101fe3bca02ec10101c63bcc7158feb00b9042600884e081c7245407180091fa21744057842880bb02a402e808a81db3d8c0f140a1820234f46ae86050c560284155842c814318ac30280071c563f6c864833300123494685910901da11dc23e8d531a0e04244bc80a102f6358a093cfd3024e42b2060c0a9015a03047e981278ba20aca091c08b015a02a44914111810e02cc23b81270afa14c47e990ad002a42a207cc0f91de634f41af8ee081f3048c01383371a91017671e81b91a79007e0b98111015e050c00f80f91c363dac02e8e0f0486381a07cc36106a2381c07c8e0e828702347114111815e05cc0d98149003e050c7288f6b00ba04420a4c08d1cad050e1b083511c7a03e4722401f803e392a07cc06f008603e20a0c43104fa099413782791be6384c6fa8df90276189486280431a3e0cbc70e8d7b1bce0c246d0876f09461e743f580571ae22c8c0bb8ab0827f0cdc1a88e03218a09e470b86f51bed04ee09d835106c2))) (q (q (ReplayFast.packedGroup 5 0x444e7843713a9009e03381db0a72235a010c3c90465007e04a8d80802f020c4604015801e442a005c011022a24240174005801e153a001c011003606a400c80fb0c3a002a000c01f00a2004400180010016040477c8ed3013609bc1328e8f1d5617fc01d8005000e3c6429080af1cfe209c70f879701c63f840c44005800a00040288011002e040404d808b00fa02cc2218014803f09e40004017800209e40d880510022000c000800b002e00fc23581bb00a9005e00581bb04690016000809b000a022c03e80db0041001600880010136000c00581b30376007c13f801700de448400240178136017400380af002d007e6ff8eb91da2447c121806f010900167048e1906c2387a001c0110002029c00082790002010c04e806d115a000c0058029000a1484057831b1eca009c00f81411d5639fc769401f8002002c1a8813f1da239fc753400580520004021809d00da35ec456801f0006002c00290c50a9e011427c802b0c6605e40168e1106a20502016c1b71d8a3b6c01a8e9480570e6470c80371e6900a63f6800300fa036c3b040279d8a3c6437a8f1e803f000409982730a32007c0008277115a000c86280270fc23b42013c00b07320c0c1a88e11036e3b1200fc0a70001000e0008f750086002c00790c5016600a4077806900060494045842b008a002400f817705ca0bca001c0010086003c04e806d005222b400584830006007466181e11995007623b80870166003c23f82870af9000e059800f0052000c00e88e4800733b46658cdb1a0a04bc0d9883e8003000401385d100061e64028800f00520482001c001010e02cc008800f0016000c016863b023e01d401588d50062013c061402d8002003c013808701660044028811f0c62005603a80151e7d000e01385d10bba185400581f5005a00cc07f80030c5a04d40dc80591a9e349c886852306820894040879b0d3a1d1a016c1f5004e17442ee800b0c7606e408f80590c6a443401e8d6e804f0004059800f001600b4013811f066607dc01581f5215a3f44057904e806706e46b0402b820235846eb810b03da0182013c001005a003c01481f50116120c0904001800218ec0158033004e356c1b08d430c7600ac00780410a9e14ec6b78fd121ca00f2013c027045a3bc42e58f370dde09d479a4041815e42b2019c0010c7600ac31a8041004e08b47788cf31e6e00cc46e40418c7600ac31a8d5b197235bc1b08d43006600f63778d6c806717442ee800f0a2e3a1c366854f0852020c078847b0259000600580011ab635840198001005a3582019c62d0c4e18ac3148d271ad6353c08983410942148c01e40018016) (ReplayFast.packedGroup 4 0xc0178013064a21ac89340178022004c0058325000600bc893886b1f7a28e40ac89f5002e271c0a389df080e0b6c5024017815e00440d8801300160c94001802f224e21c4409886b1f7a28e40ac89f50b1e28ec1d1814f0a0a016c2ae814505b60354066400b8022004c05180030096005400b800b019e04246c840158022000c007805a8027003c17c80038006083c008801d21d205d4007800307f2273401189cf0b1a004c4ea80290dfe21ac4398809109600540f88e8d01f616a4275846d02be149c25386f3093a1a5a00ac01110e21d440078023139e007400989d50d6e027a009c0a311360012003c067015e076c03c8025000e109400a80530025008e00880af01f6007400789cd07ee00aa00ec011001e000c1fc80468007000c00e802d002201244e38101083e028c1928593004628542978046805b004407d8003003a0fc400789c7147200ac51d811d00420c92015c067020201c401c821100ca001c674847f1e09007603380cb0dd2036404a83e700fa02f4856807120ee001c1d2801c800700ac04a802d0006000606580950a7e0002016c0cb003601f40ed80c9017a150429f80eb003a017c003402b802200ac07d8a250dba003c4e3836f02f228e40798823023100ae008800f03e2004408080af1476047433483248053)) (q (ReplayFast.packedGroup 2 0x62009c90521f90046008857480070834001400b80220bb2001c0030016004c00f8011001602ec04a801b012d004e05281090179002e0088013000600bc51c845f00160c9437f858f002e03ec2d4800f0116007400a815900421f244fa8a3b09d2019c00880a503b615f41fb814501560b6c43c401d8022) (q (ReplayFast.packedGroup 1 0x340028e8d21d2004401340078006003c04580150146001c069800505a6004a00ac003001e0034002814521d20b4c29f806280130024000c0030002) (ReplayFast.packedGroup 0 0x10006003c045807d00120fdc003800b01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29524 : (runProg 6 (evenMask 217) (s29524,get4 s29524 0) p29524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h64 h78 h80 h84 h88 h100 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z780 14) 16),Z4811,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u88 Z1643 88),Z5557,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2549 113),Z7248,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z154,Z3982,Z154,Z154⟩,⟨(R u84 Z1039 84),Z4952,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1962,(R Z5727 u103 103),Z1962,Z1962⟩,⟨Z2803,Z7541,Z2803,Z2803⟩⟩,⟨⟨(R Z352 u103 103),Z4219,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1310,(R Z5214 u103 103),Z1310,Z1310⟩,⟨(R Z2157 u44 44),(R Z6686 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7767 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z531,(R Z4567 u100 100),Z531,Z531⟩,⟨Z1445,Z5431,Z1445,Z1445⟩,⟨(R u45 Z2330 45),Z6954,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4833,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5600 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z7285,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4020 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1121 u24 24),Z4972,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1983,(R Z5781 u100 100),Z1983,Z1983⟩,⟨(R u113 Z2921 113),Z7607,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4332 u100 100),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1347,Z5238,Z1347,Z1347⟩,⟨Z2189,(R Z6805 u64 64),Z2189,Z2189⟩,⟨(R Z3209 u125 125),(R Z7796 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z556,(R Z4631 u103 103),Z556,Z556⟩,⟨(R u93 Z1485 93),(R Z5456 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z7047,Z2382,Z2382⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z4857,Z934,Z934⟩,⟨(R Z1815 u100 100),Z5645,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2681,Z7362,Z2681,Z2681⟩⟩,⟨⟨Z277,Z4066,Z277,Z277⟩,⟨(R Z1170 u24 24),Z5000,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2033 56),Z6082,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2979,Z7702,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R Z4439 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨Z2235,Z6846,Z2235,Z2235⟩,⟨Z3319,(R Z7842 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z577 16),Z4737,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5501,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u108 Z2467 108),Z7134,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3862,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1019 84),Z4887,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1905 109),(R Z5682 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7492,Z2754,Z2754⟩⟩,⟨⟨Z316,Z4098,Z316,Z316⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5023,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6538,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R Z3025 u63 63),Z7736,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z499,Z4520,Z499,Z499⟩,⟨Z1412,(R Z5290 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2304 45),(R Z6873 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3359⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4774 u100 100),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1564 29),Z5530,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z7174,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z785 16),Z4817,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5564 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7256 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3991,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1076 93),(R Z4956 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1967,Z5736,Z1967,Z1967⟩,⟨(R u56 Z2841 56),(R Z7545 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z357,Z4227,Z357,Z357⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨(R Z2162 u44 44),Z6742,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3180 u64 64),Z7772,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z537,(R Z4583 u100 100),Z537,Z537⟩,⟨(R u84 Z1453 84),(R Z5435 u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2334 45),(R Z7008 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4840,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),Z5606,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2603 113),Z7309,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1132 88),Z4979,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1994,(R Z5823 u103 103),Z1994,Z1994⟩,⟨(R u113 Z2934 113),Z7618,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u88 Z398 88),Z4352,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1354,Z5242,Z1354,Z1354⟩,⟨(R Z2212 u44 44),Z6829,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3246 127),(R Z7807 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z561,Z4655,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5462,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),Z7084,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z957 u20 20),(R Z4862 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1822,Z5656,Z1822,Z1822⟩,⟨(R u113 Z2714 113),Z7371,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4079,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1174,Z5005,Z1174,Z1174⟩,⟨Z2037,Z6222,Z2037,Z2037⟩,⟨Z2991,Z7707,Z2991,Z2991⟩⟩,⟨⟨(R u14 Z465 14),Z4451,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1389,(R Z5270 u100 100),Z1389,Z1389⟩,⟨(R u108 Z2281 108),Z6851,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3325,(R Z7848 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z593,(R Z4741 u100 100),Z593,Z593⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5512,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2485 u80 80),(R Z7144 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),Z4922,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1937,(R Z5708 u100 100),Z1937,Z1937⟩,⟨Z2778,Z7514,Z2778,Z2778⟩⟩,⟨⟨Z322,Z4104,Z322,Z322⟩,⟨(R u88 Z1241 88),(R Z5031 u103 103),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨(R u127 Z3043 127),Z7742,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4531,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1417 60),Z5298,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6877 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3385⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4778,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1582 93),Z5535,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z7183,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 (R u14 Z790 14) 16),Z4821,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7264 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4006,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨Z1971,(R (R Z5753 u100 100) u103 103),Z1971,Z1971⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7559,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),Z4234,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1329,(R Z5227 u103 103),Z1329,Z1329⟩,⟨(R u108 Z2173 108),Z6756,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3195,Z7782,Z3195,Z3195⟩⟩,⟨⟨Z544,(R Z4592 u103 103),Z544,Z544⟩,⟨(R u29 Z1470 29),Z5441,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7015 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,Z4844,Z901,Z901⟩,⟨Z1765,(R Z5615 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z7317,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z4044,Z251,Z251⟩,⟨(R u88 Z1137 88),(R Z4983 u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1999,Z5855,Z1999,Z1999⟩,⟨(R u60 Z2947 60),Z7688,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4384 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R u108 Z2217 108),Z6835,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7813,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z565,Z4675,Z565,Z565⟩,⟨(R u93 Z1496 93),Z5475,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7089,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3540⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,⟨Z962,Z4869,Z962,Z962⟩,⟨Z1830,(R (R Z5664 u100 100) u103 103),Z1830,Z1830⟩,⟨(R Z2731 u125 125),Z7383,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4084 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1182 88),(R Z5012 u100 100),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u56 Z2042 56),Z6370,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2995 u124 124),(R Z7711 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z475,Z4470,Z475,Z475⟩,⟨Z1402,(R Z5277 u103 103),Z1402,Z1402⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u124 124),Z6857,(R (R u108 (R Z2293 u100 100) 108) u124 124),(R (R u108 (R Z2293 u100 100) 108) u124 124)⟩,Z3333⟩,⟨⟨(R u108 Z601 108),Z4745,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1531 93),Z5519,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z7149,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4926,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1948,(R Z5712 u100 100),Z1948,Z1948⟩,⟨(R Z2783 u120 120),Z7525,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨(R u29 Z1255 29),Z5045,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6610,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3056 60),(R Z7747 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4546,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1425,Z5420,Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z6887,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3422⟩,⟨⟨Z767,Z4800,Z767,Z767⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5544 u100 100),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2523 49),Z7207,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z794 16),Z4829,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z7271 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4012 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1116 u24 24),Z4968,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1975,(R (R Z5766 u100 100) u103 103),Z1975,Z1975⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7596 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z380,Z4247,Z380,Z380⟩,⟨Z1337,Z5233,Z1337,Z1337⟩,⟨(R u108 Z2177 108),Z6771,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3205 u125 125),(R Z7786 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z550,Z4615,Z550,Z550⟩,⟨(R u29 Z1479 29),Z5449,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2358 109),Z7029,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z920 84),(R Z4851 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1791,(R Z5630 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2617 113),Z7354,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z4056,Z263,Z263⟩,⟨Z1161,(R Z4992 u100 100),Z1161,Z1161⟩,⟨Z2003,(R Z6026 u64 64),Z2003,Z2003⟩,⟨(R u60 Z2959 60),(R Z7696 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4415,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1365,Z5259,Z1365,Z1365⟩,⟨(R u108 Z2222 108),Z6840,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 Z3300 127),Z7834,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4703,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1502 29),(R Z5486 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7093,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z4877 u103 103),Z979,Z979⟩,⟨(R Z1839 u44 44),Z5674,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2747 56),(R Z7394 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z309,(R Z4091 u103 103),Z309,Z309⟩,⟨Z1200,(R Z5016 u100 100),Z1200,Z1200⟩,⟨Z2048,Z6443,Z2048,Z2048⟩,⟨(R u60 Z3003 60),Z7730,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z483,Z4496,Z483,Z483⟩,⟨Z1408,Z5283,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6861,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3341⟩,⟨⟨(R Z612 u80 80),Z4770,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1553,(R Z5524 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z7163,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4930,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1953,Z5720,Z1953,Z1953⟩,⟨Z2787,Z7535,Z2787,Z2787⟩⟩,⟨⟨(R Z348 u103 103),(R Z4214 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),Z5210,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,Z6674,Z2136,Z2136⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7758 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4558 u100 100) u103 103),Z522,Z522⟩,⟨Z1440,Z5424,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6949,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨(R Z773 u80 80),Z4804,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z5551 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z7242,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R u14 Z781 14) 16),Z4813,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u88 Z1647 88),(R Z5559 u103 103),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2550 113),Z7249,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3983,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨Z1963,(R Z5730 u103 103),Z1963,Z1963⟩,⟨(R u127 Z2828 127),Z7542,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z353,Z4220,Z353,Z353⟩,⟨Z1311,Z5215,Z1311,Z1311⟩,⟨(R Z2158 u44 44),(R Z6687 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7768 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z533,(R Z4569 u100 100),Z533,Z533⟩,⟨(R u84 Z1447 84),Z5432,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2331 45),Z6987,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4836,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5601,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z7286 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4024,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u88 Z1122 88),Z4973,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1984,(R Z5791 u103 103),Z1984,Z1984⟩,⟨(R u113 Z2927 113),Z7609,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4336,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1349,(R Z5239 u103 103),Z1349,Z1349⟩,⟨Z2209,Z6810,Z2209,Z2209⟩,⟨(R u127 Z3242 127),Z7803,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z557,(R Z4632 u103 103),Z557,Z557⟩,⟨(R u93 Z1486 93),Z5457,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z7054,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z4859 u100 100),Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z5653 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z7364,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z4070,Z286,Z286⟩,⟨(R Z1171 u24 24),(R Z5002 u100 100),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2034,(R Z6098 u64 64),Z2034,Z2034⟩,⟨Z2982,Z7703,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z452 65),Z4442,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z5266,Z1381,Z1381⟩,⟨(R u108 Z2269 108),(R Z6847 u64 64),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3320,Z7844,Z3320,Z3320⟩⟩,⟨⟨Z579,Z4738,Z579,Z579⟩,⟨(R u29 Z1507 29),Z5509,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2472 108),(R Z7136 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4889,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u109 Z1906 109),Z5691,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z7493,Z2768,Z2768⟩⟩,⟨⟨Z319,Z4099,Z319,Z319⟩,⟨(R u88 Z1235 88),Z5024,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6546,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 Z3037 127),Z7738,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z500,(R Z4522 u103 103),Z500,Z500⟩,⟨Z1413,Z5292,Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6874,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3363⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4775,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u29 Z1565 29),(R Z5532 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z7177,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z786 16),(R Z4818 u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5566,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z7257,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3994,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1077 93),Z4957,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1968,Z5738,Z1968,Z1968⟩,⟨(R u56 Z2846 56),Z7552,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z358 16),Z4228,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1323,Z5224,Z1323,Z1323⟩,⟨(R u108 Z2164 108),Z6743,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3181 u64 64),Z7773,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z539,(R Z4584 u100 100),Z539,Z539⟩,⟨(R u84 Z1456 84),Z5436,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2335 45),Z7010,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4841 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R (R Z5609 u100 100) u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2604 113),Z7311,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1133 88),Z4980,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1995,(R Z5826 u103 103),Z1995,Z1995⟩,⟨(R u113 Z2939 113),(R Z7622 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4364,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨(R Z2213 u44 44),Z6830,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3255 127),Z7808,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,Z4656,Z562,Z562⟩,⟨(R u93 Z1491 93),(R Z5466 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z7085,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z958 u20 20),(R Z4863 u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z7372,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4080,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 Z1177 88),Z5006,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u56 Z2038 56),(R Z6230 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2992,Z7708,Z2992,Z2992⟩⟩,⟨⟨(R u14 Z466 14),Z4452,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1390,(R Z5271 u100 100),Z1390,Z1390⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6853,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3327,(R Z7852 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z594,Z4742,Z594,Z594⟩,⟨(R u93 Z1527 93),(R Z5513 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z7146,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),Z4923,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1945,(R (R Z5709 u100 100) u103 103),Z1945,Z1945⟩,⟨Z2780,Z7516,Z2780,Z2780⟩⟩,⟨⟨Z323,Z4114,Z323,Z323⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z5034 u103 103),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u45 Z2084 45),Z6582,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3044 127),Z7743,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4534,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,Z5301,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R Z6880 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3405⟩,⟨⟨Z724,Z4779,Z724,Z724⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5536,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2519 113),(R Z7187 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 (R u14 Z791 14) 16),Z4824,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z7266,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4008,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1101,Z4961,Z1101,Z1101⟩,⟨Z1972,(R (R Z5761 u100 100) u103 103),Z1972,Z1972⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7580,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z366,Z4235,Z366,Z366⟩,⟨Z1330,Z5228,Z1330,Z1330⟩,⟨(R u108 Z2174 108),Z6759,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3198,Z7783,Z3198,Z3198⟩⟩,⟨⟨Z545,Z4599,Z545,Z545⟩,⟨(R u29 Z1473 29),Z5443,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7022,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),Z4847,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1770,(R Z5617 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2614 113),Z7345,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4053,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1146,Z4986,Z1146,Z1146⟩,⟨Z2000,Z5935,Z2000,Z2000⟩,⟨(R u60 Z2949 60),Z7689,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u1 Z415 1),Z4387,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨(R u108 Z2218 108),Z6837,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7814 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u16 Z566 16),Z4676,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5476,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2412 109),Z7090,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3542⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨(R u84 Z967 84),Z4871,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1831,(R Z5666 u100 100),Z1831,Z1831⟩,⟨Z2734,(R Z7387 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z299 u78 78),Z4087,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1184 88),(R (R Z5013 u100 100) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u56 Z2044 56),Z6371,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2996 u124 124),(R Z7722 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u14 Z476 14),Z4471,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1404,Z5278,Z1404,Z1404⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),Z6858,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,Z3335⟩,⟨⟨(R u108 Z606 108),Z4746,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z7151 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R Z4927 u100 100),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1949,(R Z5715 u100 100),Z1949,Z1949⟩,⟨(R Z2784 u120 120),(R Z7530 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z340,Z4210,Z340,Z340⟩,⟨(R u29 Z1260 29),Z5049,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),(R Z6626 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3061 60),Z7754,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4547,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1426 60),(R Z5421 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),Z6912,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3427⟩,⟨⟨Z768,Z4801,Z768,Z768⟩,⟨(R u93 Z1593 93),(R Z5545 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z7209,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z795 16),(R Z4830 u103 103),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z7278,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4015,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1117 u24 24),(R Z4969 u100 100),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1976,(R Z5772 u100 100),Z1976,Z1976⟩,⟨Z2893,Z7597,Z2893,Z2893⟩⟩,⟨⟨(R u88 Z382 88),Z4248,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1342,Z5235,Z1342,Z1342⟩,⟨(R u108 Z2178 108),Z6774,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3206 u125 125),Z7789,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z551,Z4616,Z551,Z551⟩,⟨(R u29 Z1481 29),Z5452,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2360 109),(R Z7030 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z923 84),Z4852,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5632,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2628,Z7356,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z264 14),Z4062,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1165,Z4993,Z1165,Z1165⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R u60 Z2962 60),Z7697,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R Z5260 u103 103),Z1368,Z1368⟩,⟨(R u108 Z2223 108),Z6842,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3306,Z7835,Z3306,Z3306⟩⟩,⟨⟨(R u16 Z571 16),Z4704,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5489,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2435,(R Z7106 u64 64),Z2435,Z2435⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,(R Z4878 u103 103),Z988,Z988⟩,⟨(R Z1843 u44 44),Z5675,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2748 56),(R Z7396 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z310,Z4094,Z310,Z310⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z5019 u100 100),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u56 Z2049 56),(R Z6446 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3007 60),(R Z7731 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z488,Z4507,Z488,Z488⟩,⟨Z1409,(R Z5285 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2300 45),(R Z6862 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4771,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5525,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z7165,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4931,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1956,Z5723,Z1956,Z1956⟩,⟨(R u56 Z2791 56),Z7536,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4215 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1304,Z5211,Z1304,Z1304⟩,⟨Z2145,Z6678,Z2145,Z2145⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7760,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4559 u100 100) u103 103),Z524,Z524⟩,⟨(R u84 Z1441 84),Z5425,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2326 109),Z6950,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨(R Z774 u80 80),Z4806,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1612 16),Z5552,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2530 49),Z7243,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z783 16),Z4815,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1650 88),(R Z5560 u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2551 113),Z7251,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z163,Z3984,Z163,Z163⟩,⟨(R u29 Z1044 29),Z4954,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1965,Z5732,Z1965,Z1965⟩,⟨(R u127 Z2831 127),Z7543,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z354,(R Z4223 u103 103),Z354,Z354⟩,⟨Z1316,Z5216,Z1316,Z1316⟩,⟨(R Z2159 u44 44),(R Z6710 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3158,Z7770,Z3158,Z3158⟩⟩,⟨⟨Z534,(R Z4571 u100 100),Z534,Z534⟩,⟨(R u84 Z1450 84),(R Z5433 u100 100),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2332 45),Z6988,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4838,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5602,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z7291 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4026,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1124 88),Z4974,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1987,Z5802,Z1987,Z1987⟩,⟨(R u113 Z2928 113),Z7610,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z392,(R Z4338 u103 103),Z392,Z392⟩,⟨Z1351,Z5240,Z1351,Z1351⟩,⟨(R Z2210 u44 44),Z6813,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3243 127),Z7805,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z559,(R Z4643 u103 103),Z559,Z559⟩,⟨(R u93 Z1487 93),Z5458,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),Z7060,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z953,(R (R Z4860 u100 100) u103 103),Z953,Z953⟩,⟨Z1819,Z5654,Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z7365,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,Z4074,Z289,Z289⟩,⟨(R Z1172 u24 24),Z5003,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2035,Z6150,Z2035,Z2035⟩,⟨Z2989,(R Z7704 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z455,Z4443,Z455,Z455⟩,⟨Z1383,(R Z5268 u100 100),Z1383,Z1383⟩,⟨(R u108 Z2272 108),Z6848,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3323,Z7846,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z582 16),Z4739,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5510,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u108 Z2473 108),Z7137,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4892,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1920 u103 103),Z5696,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z7495,Z2769,Z2769⟩⟩,⟨⟨Z320,Z4102,Z320,Z320⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5027,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6550,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u127 Z3038 127),Z7739,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z501,(R Z4523 u103 103),Z501,Z501⟩,⟨Z1414,Z5293,Z1414,Z1414⟩,⟨(R u45 Z2307 45),Z6875,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3373⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4776 u103 103),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z7180,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R u14 Z788 14) 16),Z4819,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z7259,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3998,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1083 93),(R Z4958 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,Z5741,Z1969,Z1969⟩,⟨(R u56 Z2852 56),Z7554,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z360,Z4231,Z360,Z360⟩,⟨Z1327,(R Z5225 u100 100),Z1327,Z1327⟩,⟨(R u108 Z2165 108),(R Z6747 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3182 u64 64),Z7774,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z541,(R Z4590 u103 103),Z541,Z541⟩,⟨(R Z1462 u124 124),Z5437,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7011,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4842,Z883,Z883⟩,⟨(R Z1761 u100 100),(R Z5610 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2605 113),Z7312,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z4042,Z244,Z244⟩,⟨(R u88 Z1134 88),(R Z4981 u100 100),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1996,(R Z5830 u103 103),Z1996,Z1996⟩,⟨(R Z2942 u125 125),Z7625,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨Z1356,Z5247,Z1356,Z1356⟩,⟨(R Z2214 u44 44),Z6831,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7809,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z563,Z4666,Z563,Z563⟩,⟨(R u93 Z1493 93),(R Z5468 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),Z7086,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z959 u20 20),(R Z4866 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z7375,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,(R Z4082 u100 100),Z296,Z296⟩,⟨(R u88 Z1180 88),Z5007,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2039,Z6274,Z2039,Z2039⟩,⟨(R Z2993 u124 124),Z7709,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 Z471 14),Z4462,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1396,(R Z5272 u100 100),Z1396,Z1396⟩,⟨(R (R u108 Z2291 108) u124 124),Z6854,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3328⟩,⟨⟨(R u108 Z595 108),(R Z4743 u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z7147,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4924,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1946,(R Z5710 u100 100),Z1946,Z1946⟩,⟨(R Z2781 u120 120),Z7522,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z328,Z4115,Z328,Z328⟩,⟨(R (R u88 Z1251 88) u120 120),Z5040,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u45 Z2089 45),(R Z6598 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z3049 u124 124),Z7745,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4535,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1420 60),Z5305,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R Z6882 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413⟩,⟨⟨(R u16 Z729 16),Z4782,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1590 93),Z5537,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z7205,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 (R u14 Z792 14) 16),Z4827,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5579,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z7267,Z2575,Z2575⟩⟩,⟨⟨Z178,(R Z4010 u100 100),Z178,Z178⟩,⟨Z1112,Z4964,Z1112,Z1112⟩,⟨Z1973,(R (R Z5762 u100 100) u103 103),Z1973,Z1973⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7587 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4236,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1333,Z5229,Z1333,Z1333⟩,⟨(R u108 Z2175 108),(R Z6763 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3199,Z7784,Z3199,Z3199⟩⟩,⟨⟨Z546,Z4603,Z546,Z546⟩,⟨(R u29 Z1474 29),(R Z5444 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z7026 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z906 u20 20),(R Z4849 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1788,Z5623,Z1788,Z1788⟩,⟨(R u113 Z2615 113),(R Z7352 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4054,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1148,Z4989,Z1148,Z1148⟩,⟨Z2001,Z6006,Z2001,Z2001⟩,⟨(R u60 Z2957 60),Z7691,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4403,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨(R u108 Z2219 108),(R Z6838 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3293 127),(R Z7816 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z567,Z4687,Z567,Z567⟩,⟨Z1500,(R Z5482 u103 103),Z1500,Z1500⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7091,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z970 84),Z4874,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1834,(R Z5667 u100 100),Z1834,Z1834⟩,⟨(R u56 Z2737 56),Z7390,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨Z1190,(R Z5014 u100 100),Z1190,Z1190⟩,⟨(R u56 Z2046 56),Z6382,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2998 u124 124),Z7725,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4487,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1406,Z5279,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6859,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3337⟩,⟨⟨(R u108 Z607 108),Z4749,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1535 93),(R Z5522 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z7158,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),Z4928,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1950,(R Z5717 u103 103),Z1950,Z1950⟩,⟨Z2785,Z7531,Z2785,Z2785⟩⟩,⟨⟨Z343,Z4211,Z343,Z343⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6654,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3067 60),Z7756,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z512,(R Z4555 u100 100),Z512,Z512⟩,⟨(R u60 Z1429 60),Z5422,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),(R Z6916 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3434⟩,⟨⟨(R Z771 u80 80),Z4802,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5546 u100 100),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2525 49),Z7221,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 Z797 16),Z4831,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1727,Z5596,Z1727,Z1727⟩,⟨(R u49 Z2587 49),Z7280,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4016,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1118 u24 24),Z4970,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1978,(R Z5774 u100 100),Z1978,Z1978⟩,⟨(R u49 Z2895 49),(R Z7604 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z383,Z4314,Z383,Z383⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨Z2182,(R Z6778 u64 64),Z2182,Z2182⟩,⟨(R Z3207 u125 125),(R Z7790 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z554,(R Z4623 u103 103),Z554,Z554⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5454 u100 100),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),Z7034,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z4853,Z926,Z926⟩,⟨(R (R Z1813 u100 100) u103 103),Z5638,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7357,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u14 Z267 14),Z4064,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1167,(R Z4994 u103 103),Z1167,Z1167⟩,⟨Z2031,Z6046,Z2031,Z2031⟩,⟨Z2965,Z7699,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨(R u108 Z2224 108),Z6843,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7836 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z573,Z4734,Z573,Z573⟩,⟨(R u29 Z1504 29),Z5494,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7119,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4881 u103 103),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1871,Z5678,Z1871,Z1871⟩,⟨(R u56 Z2749 56),(R Z7397 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z314,Z4095,Z314,Z314⟩,⟨(R u88 Z1229 88),(R Z5021 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u56 Z2050 56),Z6514,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3009 60),Z7733,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z489,(R Z4514 u100 100),Z489,Z489⟩,⟨Z1410,(R Z5286 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6869,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4772,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z7166 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z3975,Z139,Z139⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4932,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1957,(R Z5725 u103 103),Z1957,Z1957⟩,⟨(R u56 Z2794 56),(R Z7538 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4216 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,(R Z5212 u100 100),Z1307,Z1307⟩,⟨Z2154,Z6682,Z2154,Z2154⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7761,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4560 u100 100) u103 103),Z525,Z525⟩,⟨Z1442,Z5426,Z1442,Z1442⟩,⟨(R (R u109 Z2328 109) u125 125),Z6951,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3455⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4807,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5553,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z7245,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z784 16),(R Z4816 u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1655 u80 80),(R Z5561 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2552 113),Z7252,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3990,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1070 93),Z4955,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1966,Z5733,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),Z7544,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4226,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1321,Z5217,Z1321,Z1321⟩,⟨Z2161,Z6726,Z2161,Z2161⟩,⟨(R Z3179 u64 64),Z7771,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z536,(R Z4572 u100 100),Z536,Z536⟩,⟨Z1451,Z5434,Z1451,Z1451⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7001,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3464⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4839 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,Z5603,Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z7307,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1125 88),Z4977,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1989,Z5809,Z1989,Z1989⟩,⟨(R u113 Z2933 113),(R Z7611 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4351,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨(R Z2211 u44 44),(R Z6817 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3245 127),Z7806,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z560,Z4651,Z560,Z560⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z7082,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,(R Z4861 u100 100),Z954,Z954⟩,⟨Z1821,(R Z5655 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R Z7369 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z4078,Z292,Z292⟩,⟨(R Z1173 u24 24),(R Z5004 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 Z2036 56),Z6214,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2990,Z7706,Z2990,Z2990⟩⟩,⟨⟨Z459,Z4447,Z459,Z459⟩,⟨Z1386,(R (R Z5269 u100 100) u103 103),Z1386,Z1386⟩,⟨(R u108 Z2275 108),Z6850,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3324,(R Z7847 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R Z589 u44 44),Z4740,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1509 29),(R Z5511 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 Z2478 108),Z7142,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4896,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨Z2777,Z7513,Z2777,Z2777⟩⟩,⟨⟨Z321,Z4103,Z321,Z321⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z5030 u103 103),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6570,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u127 Z3042 127),(R Z7740 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z505,Z4527,Z505,Z505⟩,⟨Z1416,Z5296,Z1416,Z1416⟩,⟨(R u45 Z2309 45),Z6876,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3382⟩,⟨⟨(R u14 Z688 14),Z4777,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1580 93),(R Z5534 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z7182,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 (R u14 Z789 14) 16),Z4820,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5570,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z7260,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,Z4002,Z172,Z172⟩,⟨Z1091,Z4959,Z1091,Z1091⟩,⟨Z1970,Z5745,Z1970,Z1970⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7556 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 Z362 16),Z4233,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1328,Z5226,Z1328,Z1328⟩,⟨(R u108 Z2166 108),Z6753,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3183,(R Z7775 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z543,(R Z4591 u103 103),Z543,Z543⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z7012,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z900,Z4843,Z900,Z900⟩,⟨(R Z1762 u100 100),(R Z5612 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2612 113),Z7314,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4043,Z247,Z247⟩,⟨(R u88 Z1135 88),Z4982,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1998,Z5845,Z1998,Z1998⟩,⟨Z2946,(R Z7631 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4379,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z5248 u100 100),Z1357,Z1357⟩,⟨Z2215,Z6834,Z2215,Z2215⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7810,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z564,Z4667,Z564,Z564⟩,⟨(R u93 Z1494 93),(R Z5471 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z7087,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z960 u20 20),(R Z4868 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R u113 Z2726 113),(R Z7376 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4083 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1181 88),Z5010,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u56 Z2040 56),(R Z6290 u64 64),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2994 u124 124),Z7710,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z472 14),Z4463,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1401,(R Z5275 u100 100),Z1401,Z1401⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),(R Z6855 u64 64),(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,Z3331⟩,⟨⟨(R u108 Z600 108),Z4744,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1530 93),Z5516,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z7148,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4925,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1947,(R Z5711 u100 100),Z1947,Z1947⟩,⟨(R Z2782 u120 120),Z7523,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z331,Z4116,Z331,Z331⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z6606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3054 60),Z7746,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z509,Z4536,Z509,Z509⟩,⟨(R u60 Z1423 60),Z5419,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2315 109),(R Z6883 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩,⟨⟨(R Z750 u13 13),Z4799,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1591 93),Z5540,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z7206,Z2522,Z2522⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 (R u14 Z793 14) 16),(R Z4828 u100 100),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z7269,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4011 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,Z4967,Z1114,Z1114⟩,⟨Z1974,(R (R Z5763 u100 100) u103 103),Z1974,Z1974⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7589,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u16 Z371 16),Z4246,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨(R u108 Z2176 108),Z6768,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3202,Z7785,Z3202,Z3202⟩⟩,⟨⟨Z548,Z4604,Z548,Z548⟩,⟨(R u29 Z1477 29),Z5448,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z7028,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z907 u20 20),Z4850,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,(R Z5627 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z7353,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4055,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1160,Z4991,Z1160,Z1160⟩,⟨Z2002,Z6010,Z2002,Z2002⟩,⟨(R u60 Z2958 60),Z7695,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z429 u13 13),Z4404,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1362,(R Z5258 u100 100),Z1362,Z1362⟩,⟨(R u108 Z2220 108),Z6839,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3294 127),(R Z7817 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z568,Z4702,Z568,Z568⟩,⟨(R u29 Z1501 29),(R Z5483 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z7092,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z971 84),(R Z4876 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1837,(R Z5670 u100 100),Z1837,Z1837⟩,⟨(R u56 Z2738 56),(R Z7391 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z308,(R Z4090 u103 103),Z308,Z308⟩,⟨Z1193,(R Z5015 u100 100),Z1193,Z1193⟩,⟨(R u56 Z2047 56),Z6430,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,(R Z7726 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z478 14),Z4495,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1407,Z5280,Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6860,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3339⟩,⟨⟨(R u108 Z611 108),Z4769,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1552 u78 78),Z5523,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2509 113),(R Z7162 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),(R Z4929 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1951,Z5719,Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z7533,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z347,Z4212,Z347,Z347⟩,⟨(R u93 Z1286 93),Z5209,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z6670 u64 64),Z2133,Z2133⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7757,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z519,(R Z4556 u100 100),Z519,Z519⟩,⟨(R u60 Z1432 60),(R Z5423 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2321 109),Z6918,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451⟩,⟨⟨(R Z772 u80 80),(R Z4803 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5549 u100 100),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2526 49),Z7240,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4832,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5598 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z7282 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R Z4019 u103 103),Z194,Z194⟩,⟨(R Z1119 u24 24),(R Z4971 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1981,(R Z5777 u100 100),Z1981,Z1981⟩,⟨Z2916,Z7606,Z2916,Z2916⟩⟩,⟨⟨(R u88 Z385 88),Z4326,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1345,(R Z5237 u100 100),Z1345,Z1345⟩,⟨Z2187,Z6798,Z2187,Z2187⟩,⟨(R Z3208 u125 125),(R Z7795 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z555,(R Z4627 u103 103),Z555,Z555⟩,⟨(R u93 Z1484 93),Z5455,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z7039,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z4854,Z929,Z929⟩,⟨(R (R Z1814 u100 100) u103 103),Z5641,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7361 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4065,Z270,Z270⟩,⟨(R Z1169 u24 24),Z4997,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2032,Z6062,Z2032,Z2032⟩,⟨Z2978,Z7701,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),(R Z4438 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,⟨(R u108 Z2225 108),Z6845,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3317,(R Z7839 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z576 16),Z4736,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1505 29),Z5497,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2466 108),Z7120,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),Z4883,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1873 45),(R Z5681 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2750 56),Z7490,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z315,Z4096,Z315,Z315⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5022,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2071,Z6534,Z2071,Z2071⟩,⟨Z3015,Z7735,Z3015,Z3015⟩⟩,⟨⟨Z495,(R Z4515 u100 100),Z495,Z495⟩,⟨Z1411,(R Z5287 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6872,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4773,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5527,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z7171 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨(R u84 Z1035 84),Z4935,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1961,(R Z5726 u103 103),Z1961,Z1961⟩,⟨(R u56 Z2797 56),Z7540,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4218,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1309,Z5213,Z1309,Z1309⟩,⟨Z2156,Z6683,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7762 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z530,(R Z4563 u100 100),Z530,Z530⟩,⟨(R u84 Z1444 84),Z5429,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2329,Z6953,Z2329,Z2329⟩,Z3456⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4808,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u88 Z1641 88),Z5554,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2532 49),(R Z7247 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29524 ok29524)
