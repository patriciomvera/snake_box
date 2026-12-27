import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s25060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828892922937388) (lf 57349) (lf 57349)) (node (lf 12148170899) (lf 954858784151830574) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1130533262130511942) (lf 6510223433) (lf 6510223433)) (lf 134705544077493)) (node (node (lf 2751537159) (lf 10939531328) (lf 2751537159) (lf 2751537159)) (node (lf 35737953558569) (lf 900819987475267638) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (lf 69826975227967)) (node (node (lf 1499287) (lf 139651063988320) (lf 1499287) (lf 1499287)) (node (lf 581699) (lf 9372081006510169096264) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 6125057705276382412822) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 8486322024707295297670) (lf 1144052852273938472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 1130494775464869902) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307900154029) (lf 936857580050448454) (lf 130307900154029) (lf 130307900154029)) (lf 3539297))) (node (node (node (lf 1335435) (lf 1135002774548742190) (lf 1335435) (lf 1335435)) (node (lf 93091568025196665124454420) (lf 1117009267498057774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972254741) (lf 138005084799064) (lf 48933972254741) (lf 48933972254741)) (lf 140204444672243)) (node (node (lf 106501) (lf 963880284506996808) (lf 106501) (lf 106501)) (node (lf 417835) (lf 1144014369366736950) (lf 417835) (lf 417835)) (node (lf 761941) (lf 9076626823570268815372) (lf 761941) (lf 761941)) (lf 3252619)) (node (node (lf 1515669) (lf 1144008871808172072) (lf 1515669) (lf 1515669)) (node (lf 117111747322053) (lf 9298122900026426048596) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 114359276273686) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 90068884478223274941366282) (lf 7527091331768779194412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876619) (lf 1130533258775068692) (lf 876619) (lf 876619)) (node (lf 7449927727) (lf 16375513176) (lf 7449927727) (lf 7449927727)) (lf 3244399))) (node (node (node (lf 9463472261) (lf 107214464090164) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759956) (lf 954862082686713908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 5460866824533992112136) (lf 65426915254343) (lf 65426915254343)) (lf 9372063017957968363702)) (node (node (lf 95667109314694) (lf 963886874261880899) (lf 95667109314694) (lf 95667109314694)) (node (lf 532541) (lf 136353669611584) (lf 532541) (lf 532541)) (node (lf 1827031) (lf 9002686725987477143566) (lf 1827031) (lf 1827031)) (lf 3408145)) (node (node (lf 303139) (lf 1135007169977434152) (lf 303139) (lf 303139)) (node (lf 5839052807) (lf 1130480481410842632) (lf 5839052807) (lf 5839052807)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959)) (lf 3260743)) (node (node (lf 11611234445) (lf 918828888426643500) (lf 11611234445) (lf 11611234445)) (node (lf 130305886871749) (lf 1130504672680280102) (lf 130305886871749) (lf 130305886871749)) (lf 15906709713) (lf 3506557))) (node (node (node (lf 2617368583) (lf 1135007169977540662) (lf 2617368583) (lf 2617368583)) (node (lf 101717107859607) (lf 9371900851529957670964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 9076626821371245559816) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1040507)) (node (node (lf 5704687637) (lf 136353803845699) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 9298077857433082495048) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 7305793436785970806798) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 1026915284114751620) (lf 954875276826345512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 16845438984) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 7674737348549831868472) (lf 7449976939) (lf 7449976939)) (lf 3424599)) (node (node (lf 11745452199) (lf 810743594733699118) (lf 11745452199) (lf 11745452199)) (node (lf 5436399631) (lf 1130537659237564472) (lf 5436399631) (lf 5436399631)) (lf 13724904574675183108148) (lf 112161125400616)))) (node (node (node (node (lf 548871) (lf 107213927219244) (lf 548871) (lf 548871)) (node (lf 8929043885775664726162) (lf 1135002771931004974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 13288562758) (lf 5839167571) (lf 5839167571)) (lf 9150688575524852891828)) (node (node (lf 13490004103) (lf 16644595776) (lf 13490004103) (lf 13490004103)) (node (lf 12416639157) (lf 1117004869988352054) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 666609716570521612) (lf 1827019) (lf 1827019)) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 139654621323390) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 9371900864724097204300) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 7674593214670058078230) (lf 15638241445) (lf 15638241445)) (lf 3391797)) (node (node (lf 31338833174537) (lf 7895990184446622285868) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 1130531059349127182) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980484301) (lf 13288276038) (lf 16980484301) (lf 16980484301)) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 98966985769012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573477) (lf 1117010367009701934) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 1130534363923857512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204444672215)) (node (node (lf 5167751181) (lf 1135017070347386952) (lf 5167751181) (lf 5167751181)) (node (lf 1548459) (lf 963880277192015936) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 114358605185036) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 4093812749) (lf 1144009971319816232) (lf 4093812749) (lf 4093812749)) (node (lf 117111478853765) (lf 1135043459767304276) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 91270471270436) (lf 7986798663) (lf 7986798663)) (lf 3473729)) (node (node (lf 11745452171) (lf 918828887084367916) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 16845537300) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040943791) (lf 3277173))) (node (node (node (lf 10000375941) (lf 1144013269854871604) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 1135006070465888308) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 82472499068936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9372058511608756486326)) (node (node (lf 5435924489) (lf 116554675683395) (lf 5435924489) (lf 5435924489)) (node (lf 8389107765) (lf 136353803845696) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 7231871352502177021966) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195157)) (node (node (lf 1351843) (lf 117653516058664) (lf 1351843) (lf 1351843)) (node (lf 127008023044231) (lf 1130494775062216712) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621353597059760168) (lf 101166210285606) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3375437)) (node (node (lf 12684992653) (lf 954857685445673004) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 1130531060959739942) (lf 114912724033677) (lf 114912724033677)) (lf 130857723298000) (lf 3408255))) (node (node (node (lf 9597689991) (lf 109964249595968) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418967) (lf 1144013269855109172) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 891787498916200456) (lf 53332287348809) (lf 53332287348809)) (lf 2056427)) (node (node (lf 117110136283283) (lf 1135024766928781398) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564855) (lf 1117009269242888264) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 8707754993589701623822) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 30239724216359) (lf 1144026463994478632) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1130504670935449612) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 8560226100085774745656) (lf 16040943819) (lf 16040943819)) (lf 3277145)) (node (node (lf 16040452263) (lf 1116991675311751214) (lf 16040452263) (lf 16040452263)) (node (lf 7449665551) (lf 1130512371275055172) (lf 7449665551) (lf 7449665551)) (lf 139104664576213) (lf 116561319460904)))) (node (node (node (node (lf 1204357) (lf 1144008871808360492) (lf 1204357) (lf 1204357)) (node (lf 64324987412501) (lf 9298059828740921819182) (lf 64324987412501) (lf 64324987412501)) (node (lf 14295916691) (lf 1130533262801600592) (lf 14295916691) (lf 14295916691)) (lf 69826975260759)) (node (node (lf 2885787659) (lf 139646432968739) (lf 2885787659) (lf 2885787659)) (node (lf 136351858475188) (lf 1117009268034928694) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056395) (lf 7231862344203410636812) (lf 2056395) (lf 2056395)) (lf 1148555360443547838)) (node (node (lf 14429905047) (lf 810742494416699432) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 136353132838988) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8781397859094644441110) (lf 16443547845) (lf 16443547845)) (lf 3473719)) (node (node (lf 57728185999397) (lf 9371729710346070769708) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1130485979774369812) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 1071971067906162768) (lf 139104127590573) (lf 139104127590573)) (lf 3309929))) (node (node (node (lf 2483101701) (lf 918833285130903604) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 1144009971320225838) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1130534364192292972) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983)) (node (node (lf 112161729912970) (lf 112161125564492) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056383) (lf 1144024264971190336) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 6051207674188580175886) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 156136825651220) (lf 954862082686615592) (lf 156136825651220) (lf 156136825651220)) (node (lf 8412670172896167502018) (lf 1135024762163822678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 9002839860469435924516) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 1417261) (lf 136350985093164) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1130512368188047382) (lf 59928820162629) (lf 59928820162629)) (lf 140203773485231) (lf 3449251))) (node (node (node (lf 13221666949) (lf 954863187500105782) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508503) (lf 9298059832039456702516) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 8560027915313891016712) (lf 118211661586583) (lf 118211661586583)) (lf 136905641238713)) (node (node (lf 149538950184968) (lf 136353670520916) (lf 149538950184968) (lf 149538950184968)) (node (lf 12685058221) (lf 138546787385408) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 8560036925811680657422) (lf 843877) (lf 843877)) (lf 3277079)) (node (node (lf 1351717) (lf 139646432968744) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1130517864806744072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353596925313064) (lf 8560226090190170095654) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3408207)) (node (node (lf 1433647) (lf 9371909854331165917228) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1130538757541249062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880275) (lf 116559171977283))) (node (node (node (lf 10134610055) (lf 116553870213155) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925158) (lf 918834384642506806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346960968) (lf 8560226073697495678984) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 114852565098911132447113276)) (node (node (lf 117110136283269) (lf 16643784771) (lf 117110136283269) (lf 117110136283269)) (node (lf 2089151) (lf 1117010368754532424) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069)) (lf 3457321)) (node (node (lf 88859811120682653817520134) (lf 1144030862041055272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 76974069055500) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429613) (lf 127555697705016) (lf 68726792429613) (lf 68726792429613)) (lf 3473755)) (node (node (lf 8781505959233624260750) (lf 7379517380278345973806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879004368910) (lf 1130534361507938372) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 139104933028053) (lf 138551552344104)))) (node (node (node (node (lf 1204359) (lf 95663954444323) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 1117004869451481134) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 16846028880) (lf 1744981) (lf 1744981)) (lf 69826975031351)) (node (node (lf 13624270987) (lf 918844280247222339) (lf 13624270987) (lf 13624270987)) (node (lf 1007677) (lf 1117010367546572854) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 7305739392490930634764) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 1237129) (lf 954857684640038952) (lf 1237129) (lf 1237129)) (node (lf 97926090784102505085681668) (lf 1144050658485190732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 101165136543766) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 10920940896786378440712) (lf 1116991675177533484) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044949476249747592) (lf 1130512368053829652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 135253889826896) (lf 1957999) (lf 1957999)) (lf 3244397))) (node (node (node (lf 4630618117) (lf 963869282075697204) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460757) (lf 819754092523339828) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 1130538762373087342) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310323383)) (node (node (lf 122887) (lf 136353133649996) (lf 122887) (lf 122887)) (node (lf 1126004373065187498) (lf 136353132675136) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778327) (lf 7674521152677973508110) (lf 778327) (lf 778327)) (lf 3260681)) (node (node (lf 1826967) (lf 900819985864507432) (lf 1826967) (lf 1826967)) (node (lf 8412670172895966150788) (lf 9372081014206750490710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 108862657576996) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 11068532857727317475340) (lf 7822320301741961707564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344237589254090412032012) (lf 1130537656955863062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1958125) (lf 3391869))) (node (node (node (lf 1006706695) (lf 100066497658934) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 1117004869854134324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 8560036922513145774088) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1121531563521933496)) (node (node (lf 945853788350218387) (lf 1144030862041055299) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564735) (lf 1144052852273938496) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581)) (lf 3473693)) (node (node (lf 99517413499013) (lf 109957605818408) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016101) (lf 127554489745446) (lf 16712016101) (lf 16712016101)) (lf 3391829)) (node (node (lf 11142328850567594852390) (lf 1135043457082949676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 138001058037816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157) (lf 100060054863912))) (node (node (node (lf 13355901063) (lf 117658683621440) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 136351656181814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 127552476479496) (lf 778315) (lf 778315)) (lf 1139548161054572732)) (node (node (lf 10256777044238822162438) (lf 138551552344160) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028284) (lf 1135017065582428232) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 108861583835156) (lf 7047258149) (lf 7047258149)) (lf 3326251)) (node (node (lf 819750800901554310) (lf 138546787385384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 1130537656284774412) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726093) (lf 108864805060676) (lf 15906726093) (lf 15906726093)) (lf 3408225)) (node (node (lf 3691421747) (lf 9297978763947629002798) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 16845930564) (lf 663625) (lf 663625)) (lf 136905641074869) (lf 819749701120606252))))) (node (node (node (node (node (lf 155653) (lf 963864884029186092) (lf 155653) (lf 155653)) (node (lf 16308936883) (lf 963865983540789294) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 1130534361642156102) (lf 14027432137) (lf 14027432137)) (lf 9298276040563618513108)) (node (node (lf 4899020807) (lf 6442999872) (lf 4899020807) (lf 4899020807)) (node (lf 35737953542185) (lf 1117002670965063734) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 6051198665889813790732) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118)) (node (node (lf 1761431) (lf 138555109433468) (lf 1761431) (lf 1761431)) (node (lf 614467) (lf 954875277631717452) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 6789140491931134230550) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 31338833174565) (lf 6641611587432091074604) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 1130504671069667342) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484325) (lf 8560226107782356140102) (lf 16980484325) (lf 16980484325)) (lf 3162467))) (node (node (node (lf 1597579) (lf 1144009973803499566) (lf 1597579) (lf 1597579)) (node (lf 101716973740197) (lf 9298113871936450363438) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 138005219033176) (lf 64327403610133) (lf 64327403610133)) (lf 136905775538391)) (node (node (lf 368653) (lf 109964249792584) (lf 368653) (lf 368653)) (node (lf 11585104751533025017898) (lf 1135043457754038326) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8389369933) (lf 101164465455116) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 12416360585) (lf 95661806960680) (lf 12416360585) (lf 12416360585)) (node (lf 125907840344261) (lf 136353669709908) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 10067050518) (lf 7986864231) (lf 7986864231)) (lf 3375425)) (node (node (lf 11745468587) (lf 819749696624312364) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1130534358286712852) (lf 15772262603) (lf 15772262603)) (node (lf 8523735087) (lf 16509747288) (lf 8523735087) (lf 8523735087)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 136351522775092) (lf 10000343173) (lf 10000343173)) (node (lf 9002839869819446395028) (lf 963869282075672628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 6789032397843495747592) (lf 48934106488855) (lf 48934106488855)) (lf 9372063017957968232630)) (node (node (lf 1006739465) (lf 963886881576763476) (lf 1006739465) (lf 1006739465)) (node (lf 8389140541) (lf 1135023662652096576) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 9076473702282449567758) (lf 2089183) (lf 2089183)) (lf 3457297)) (node (node (lf 319523) (lf 109955995140136) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1130481580922486792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7674674288259443916838) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 12684992677) (lf 1117004869317263404) (lf 12684992677) (lf 12684992677)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (lf 1941737) (lf 3539325))) (node (node (node (lf 2617434119) (lf 1135014320695902262) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669479) (lf 963869282746941492) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 101164197019656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072827)) (node (node (lf 10182981059645083369476) (lf 136353804738646) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523341879) (lf 9371864833728054919240) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 7674737325460087685134) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 1026919682161262724) (lf 112156629106728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 1130481581190922252) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 891813887195267128) (lf 7315742795) (lf 7315742795)) (lf 3490135)) (node (node (lf 11745452175) (lf 7527082325669036064814) (lf 11745452175) (lf 11745452175)) (node (lf 7449747471) (lf 1107986671658254392) (lf 7449747471) (lf 7449747471)) (lf 139104933028083) (lf 112163272884264)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135001675037114412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1144009971319963694) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 16845946950) (lf 5704933395) (lf 5704933395)) (lf 9298262528114529304756)) (node (node (lf 13490004101) (lf 138549404860480) (lf 13490004101) (lf 13490004101)) (node (lf 136901614297269) (lf 9298077847537477845046) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 8559955859918876213260) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718)) (node (node (lf 14429642899) (lf 1144052854756982908) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 963882476886474828) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 747680007421476886) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 57728185999399) (lf 783720899605282860) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 1130533258372415502) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484269) (lf 127556637229126) (lf 16980484269) (lf 16980484269)) (lf 3178857))) (node (node (node (lf 1089541) (lf 900818892459933748) (lf 1089541) (lf 1089541)) (node (lf 134702322573461) (lf 9371909855430677545006) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 1130537662458789992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204444672183)) (node (node (lf 94567463469188) (lf 954875284275494988) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056381) (lf 109957605818432) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 5534689832924518449166) (lf 16980353237) (lf 16980353237)) (lf 3416479)) (node (node (lf 6241296397) (lf 98960341893160) (lf 6241296397) (lf 6241296397)) (node (lf 125908377247941) (lf 1144050659022061652) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 7305739405685070168100) (lf 7986798631) (lf 7986798631)) (lf 3506497)) (node (node (lf 15772016811) (lf 954857684640202796) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (lf 17114718439) (lf 3228023))) (node (node (node (lf 11074117765) (lf 100066497396790) (lf 11074117765) (lf 11074117765)) (node (lf 65425170178103) (lf 1144013269854847028) (lf 65425170178103) (lf 65425170178103)) (node (lf 103366625961301253300994070) (lf 6125057697579801018376) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905775554793)) (node (node (lf 149534520999944) (lf 116561319559252) (lf 149534520999944) (lf 149534520999944)) (node (lf 499757) (lf 1135024762163740736) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 7305658328797149446158) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277077)) (node (node (lf 1368227) (lf 6442975272) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 1130504670667014152) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282128667113555558440) (lf 7674737338654227218470) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391821)) (node (node (lf 15906218125) (lf 1117009267363840044) (lf 15906218125) (lf 15906218125)) (node (lf 130306960629957) (lf 1130533259983028262) (lf 130306960629957) (lf 130306960629957)) (lf 7986913395) (lf 3473791))) (node (node (node (lf 10134560903) (lf 112161125400640) (lf 10134560903) (lf 10134560903)) (node (lf 105015642742935) (lf 1135043457619820596) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 8560181037701221892104) (lf 53332287332425) (lf 53332287332425)) (lf 2072701)) (node (node (lf 12147925125) (lf 1144031961552699459) (lf 12147925125) (lf 12147925125)) (node (lf 17114325175) (lf 9298113886230101524552) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 8781541969884674048014) (lf 1990851) (lf 1990851)) (lf 3260711)) (node (node (lf 30239321546759) (lf 963886874261880872) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933703852101) (lf 1130511268005314572) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 114361557975096) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 16040452239) (lf 9297969756748374245422) (lf 16040452239) (lf 16040452239)) (node (lf 12322848423588385046542) (lf 138001863344196) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 139104664576181) (lf 117660831105064)))) (node (node (node (node (lf 1335429) (lf 819750794189783086) (lf 1335429) (lf 1335429)) (node (lf 31339638464533) (lf 9371846805035894243374) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1130534362313244752) (lf 16309215443) (lf 16309215443)) (lf 69826975260727)) (node (node (lf 9814001136676590682123) (lf 139648916504640) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 516157) (lf 9298113876334496874550) (lf 516157) (lf 516157)) (node (lf 1126021967398977738) (lf 9002749775282748817420) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1148555359906676926)) (node (node (lf 1237141) (lf 819749693805658152) (lf 1237141) (lf 1237141)) (node (lf 55531042086981) (lf 1135019264605683788) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 9002758787979561713686) (lf 16443547813) (lf 16443547813)) (lf 3506487)) (node (node (lf 57727112224777) (lf 810742495222071340) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 1130494775867523092) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307497500845) (lf 13959364688) (lf 130307497500845) (lf 130307497500845)) (lf 3342697))) (node (node (node (lf 4630585349) (lf 954862087988478004) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025317) (lf 1135043457217167406) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 1130537662727225452) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310421719)) (node (node (lf 112161729912964) (lf 112156629106755) (lf 112161729912964) (lf 112161729912964)) (node (lf 1466539) (lf 954875276826345536) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 6124994650483552600078) (lf 6510338135) (lf 6510338135)) (lf 3383707)) (node (node (lf 156136825651212) (lf 98962489376808) (lf 156136825651212) (lf 156136825651212)) (node (lf 7822338331541218279556) (lf 1144031961552781398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 9076626836764408348708) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 59926403964965) (lf 1135001672419377196) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1130531059885998102) (lf 44535388872717) (lf 44535388872717)) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 13221798021) (lf 954863182198366262) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 9371846808334429126708) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 90169080578056) (lf 135804653068487) (lf 135804653068487)) (lf 136905708437736)) (node (node (lf 1543675923) (lf 1135023665269669972) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 139646433230912) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 8707610878401625505806) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 29140078370853) (lf 918844280247222312) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 137997836812296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016103) (lf 114360350015526) (lf 16712016103) (lf 16712016103)) (lf 3457359)) (node (node (lf 61026049810471) (lf 136350985355308) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 16845684774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880243) (lf 94568939094056))) (node (node (node (lf 11208351879) (lf 116559171977280) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 954863182198341686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 114358336749576) (lf 778333) (lf 778333)) (lf 139104664527037)) (node (node (lf 954862087049461892) (lf 16644595808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047702584) (lf 9298122893429356281928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 6124994653782087483412) (lf 7315726437) (lf 7315726437)) (lf 3506473)) (node (node (lf 100617059360903) (lf 117654187327528) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 137998105247756) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 129754720993336) (lf 68726792233005) (lf 68726792233005)) (lf 3539291)) (node (node (lf 1433773) (lf 7896026214343152943150) (lf 1433773) (lf 1433773)) (node (lf 1712209) (lf 1130537660042870852) (lf 1712209) (lf 1712209)) (lf 139104933028021) (lf 139648916504616)))) (node (node (node (node (lf 1335431) (lf 95668451147822) (lf 1335431) (lf 1335431)) (node (lf 93089501971846011145191444) (lf 9298077843139431333934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972369429) (lf 138004279394392) (lf 48933972369429) (lf 48933972369429)) (lf 65427854778423)) (node (node (lf 909820592747806859) (lf 918844288233209928) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 516147) (lf 9298122883533751631926) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 7674674273965792755724) (lf 8389402717) (lf 8389402717)) (lf 3195139)) (node (node (lf 1515671) (lf 94564442800168) (lf 1515671) (lf 1515671)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 7305793441184017317910) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 10920940896786378424328) (lf 9297969755648862617644) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044949476249731208) (lf 1130517865612050452) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735147) (lf 15570108504) (lf 8523735147) (lf 8523735147)) (lf 3260781))) (node (node (node (lf 2483200005) (lf 98962489376803) (lf 2483200005) (lf 2483200005)) (node (lf 134702322458773) (lf 819754094670823476) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 16846274670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310192311)) (node (node (lf 385039) (lf 1135019264605519939) (lf 385039) (lf 385039)) (node (lf 1548349) (lf 1144026463994478656) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 675618015336906766) (lf 8523604055) (lf 8523604055)) (lf 3293449)) (node (node (lf 1826959) (lf 963870381587218472) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 138555109113952) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 114360215797796) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 11068532865973856059404) (lf 900814489917128748) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 1130538756467507222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040927441) (lf 3416479))) (node (node (node (lf 1543577607) (lf 100062001127478) (lf 1543577607) (lf 1543577607)) (node (lf 93696104703966975552176150) (lf 9371864822732938641460) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 91268592222216) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905708339384)) (node (node (lf 1220629) (lf 1144030866671910996) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 7822338331533634011208) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 7305739393590442262542) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 125906229502117) (lf 136352864206888) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1130537656016338952) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 7305793459875714990136) (lf 15638241481) (lf 15638241481)) (lf 3424597)) (node (node (lf 11142328842320922066958) (lf 1144050656337707052) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898083468) (lf 1130531062167699512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727329415221) (lf 10939269160))) (node (node (node (lf 13356032135) (lf 117653516083264) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 1135007169977516086) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 130851011411976) (lf 680011) (lf 680011)) (lf 1139548160517701820)) (node (node (lf 1237139) (lf 139646433230883) (lf 1237139) (lf 1237139)) (node (lf 175926223028280) (lf 1144024264971386952) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 936830092259754004) (lf 7852630117) (lf 7852630117)) (lf 3391789)) (node (node (lf 1035927981531652258) (lf 139646433230888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 1130538755796418572) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 114362363281476) (lf 15906726061) (lf 15906726061)) (lf 3473761)) (node (node (lf 3691405331) (lf 9371765740242601426990) (lf 3691405331) (lf 3691405331)) (node (lf 794705) (lf 1130517868967493702) (lf 794705) (lf 794705)) (lf 139104664461525) (lf 94568939257900))))) (node (node (node (node (node (lf 155655) (lf 94568939520044) (lf 155655) (lf 155655)) (node (lf 12282388627) (lf 95663954591790) (lf 12282388627) (lf 12282388627)) (node (lf 14027423944) (lf 1130537660177088582) (lf 14027423944) (lf 14027423944)) (lf 9298276040563618513076)) (node (node (lf 4899282953) (lf 13087014976) (lf 4899282953) (lf 4899282953)) (node (lf 1405154423445291048) (lf 7822338321638029361206) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2056413) (lf 6789068428839538032652) (lf 2056413) (lf 2056413)) (lf 14093884496544902529086)) (node (node (lf 12282159239) (lf 138555109695612) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 1117009269511323724) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 7231871356900223533078) (lf 16443580645) (lf 16443580645)) (lf 3457327)) (node (node (lf 22542605918217) (lf 783720897457799212) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1130511268139532302) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 114362497499206) (lf 15906676941) (lf 15906676941)) (lf 3228003))) (node (node (node (lf 1335443) (lf 1144009971319988270) (lf 1335443) (lf 1335443)) (node (lf 134702591025331) (lf 9371900848231422787630) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 2056280) (lf 64327135043605) (lf 64327135043605)) (lf 136905775538359)) (node (node (lf 630797) (lf 136352864206915) (lf 630797) (lf 630797)) (node (lf 1564861) (lf 918844280247222336) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 882782498684698636) (lf 761933) (lf 761933)) (lf 3285391)) (node (node (lf 1515657) (lf 95663954444328) (lf 1515657) (lf 1515657)) (node (lf 112713432342661) (lf 1135023662652194900) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 6789149506826970382372) (lf 7449927751) (lf 7449927751)) (lf 3408193)) (node (node (lf 11611234443) (lf 1116992774689177644) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130537656821645332) (lf 13758980235) (lf 13758980235)) (node (lf 13503584176538450182190) (lf 135255500439656) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1135006073083625524) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 98962489475124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 7674476113383164837896) (lf 65426915254295) (lf 65426915254295)) (lf 9150697582724241866934)) (node (node (lf 5435940877) (lf 116554675683363) (lf 5435940877) (lf 5435940877)) (node (lf 4094074925) (lf 1144030862041055296) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 7305649321597894688782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490065)) (node (node (lf 352291) (lf 112155286831144) (lf 352291) (lf 352291)) (node (lf 127008023060679) (lf 1130484879457419272) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139051561) (lf 8560118003799113007142) (lf 57731139051561) (lf 57731139051561)) (lf 3342663)) (node (node (lf 11611185293) (lf 9298077842039919706156) (lf 11611185293) (lf 11611185293)) (node (lf 121510062301381) (lf 1130512369261789222) (lf 121510062301381) (lf 121510062301381)) (lf 1941713) (lf 3359103))) (node (node (node (lf 4764917767) (lf 1144014369366499382) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669463) (lf 136351522226228) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 107761266884616) (lf 53332287348821) (lf 53332287348821)) (lf 2089211)) (node (node (lf 12147925139) (lf 1135024764781297750) (lf 12147925139) (lf 12147925139)) (node (lf 8523341871) (lf 7896161336625625464904) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 891790797451083790) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 136353132675112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 1130484879725854732) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 108863999754296) (lf 7315742763) (lf 7315742763)) (lf 3178841)) (node (node (lf 12819226791) (lf 7822230230848925761582) (lf 12819226791) (lf 12819226791)) (node (lf 7449698375) (lf 1130538758749208632) (lf 7449698375) (lf 7449698375)) (lf 136905641320661) (lf 116559171977256)))) (node (node (node (node (lf 1106053) (lf 1144008871808172067) (lf 1106053) (lf 1106053)) (node (lf 31339638579237) (lf 7527172397661583638574) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 138002668650576) (lf 14430150867) (lf 14430150867)) (lf 9298276040562678857908)) (node (node (lf 109960357789828) (lf 138546787147840) (lf 109960357789828) (lf 109960357789828)) (node (lf 16711622839) (lf 9371864823832450269238) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 7674521151578461880332) (lf 1728715) (lf 1728715)) (lf 1148555360443678942)) (node (node (lf 12282159239) (lf 1144052852273938499) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 1117010369022967884) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 8560036930209727168534) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 57727112241161) (lf 1116988376642601004) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1130537656418992142) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906480301) (lf 134153707094086) (lf 15906480301) (lf 15906480301)) (lf 3211625))) (node (node (node (lf 872488965) (lf 900827139937992756) (lf 872488965) (lf 872488965)) (node (lf 103916265447589) (lf 136351119573038) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 1130538761970434152) (lf 117112149942421) (lf 117112149942421)) (lf 136905775440087)) (node (node (lf 112159649513604) (lf 963882476215304259) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564851) (lf 136352864206912) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 6124985643284297842702) (lf 16980353229) (lf 16980353229)) (lf 3482023)) (node (node (lf 156134677839884) (lf 900818886352863272) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111747289221) (lf 9372081013107238862932) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 828752497295687716) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 15771984011) (lf 963864884029161516) (lf 15771984011) (lf 15771984011)) (node (lf 42336231399437) (lf 1130504671606538262) (lf 42336231399437) (lf 42336231399437)) (lf 16040911023) (lf 3252619))) (node (node (node (lf 13221601413) (lf 900819991971561526) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 900818887963639860) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 6789140484234552836104) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775554745)) (node (node (lf 149538950201356) (lf 136353670258772) (lf 149538950201356) (lf 149538950201356)) (node (lf 8389107757) (lf 1144031961552699456) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 7674593210272011567118) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162391)) (node (node (lf 1400995) (lf 16643522600) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 1130511267736879112) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282128667113555558440) (lf 108862791794726) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457357)) (node (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1130534359494672422) (lf 121509793800333) (lf 121509793800333)) (lf 16577896691) (lf 3506559))) (node (node (node (lf 11208302727) (lf 112155286855744) (lf 11208302727) (lf 11208302727)) (node (lf 135801968320663) (lf 1144050656874577972) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549287205854937160) (lf 108860778528776) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 14020088513050675216444)) (node (node (lf 14295408773) (lf 1144031966183538774) (lf 14295408773) (lf 14295408773)) (node (lf 1564847) (lf 9371900862525073948744) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 9076689875064563744782) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 30239724199943) (lf 116554675683368) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 1130512367516958732) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 12348751928) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 131403384971407) (lf 9371756733043346669614) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879407054862) (lf 1130531062973005892) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 134706483601589) (lf 10939531304)))) (node (node (node (node (lf 1597573) (lf 95668450885678) (lf 1597573) (lf 1597573)) (node (lf 64325255864357) (lf 7822338317239982850094) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1130537660848177232) (lf 14430134419) (lf 14430134419)) (lf 65428660084791)) (node (node (lf 9597722763) (lf 139646432993344) (lf 9597722763) (lf 9597722763)) (node (lf 499763) (lf 9371900852629469298742) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 6789149493632830849036) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 10134659209) (lf 94562295316520) (lf 10134659209) (lf 10134659209)) (node (lf 46734412128261) (lf 1144026463994642508) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 9076545764274534137878) (lf 15369543845) (lf 15369543845)) (lf 3178809)) (node (node (lf 57728185999369) (lf 7527082324569524437036) (lf 57728185999369) (lf 57728185999369)) (node (lf 936859236700815496) (lf 1130504671472320532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127393965) (lf 127557308317776) (lf 139104127393965) (lf 139104127393965)) (lf 3178861))) (node (node (node (lf 1409392645) (lf 954862082686738484) (lf 1409392645) (lf 1409392645)) (node (lf 103915996881045) (lf 1144050656471924782) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 16846258284) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421687)) (node (node (lf 1171471) (lf 112163273048140) (lf 1171471) (lf 1171471)) (node (lf 2056371) (lf 963882476215304256) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 7231799294908138962958) (lf 794719) (lf 794719)) (lf 3178761)) (node (node (lf 1279072875734794252) (lf 136351521865768) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8412634141899923931268) (lf 1135043459901522006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 101166076067876) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 59926403915789) (lf 1144008871808335916) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1130533258909286422) (lf 59928820162573) (lf 59928820162573)) (lf 1144045712696983726) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 963870381587324982) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93694038668630720082395158) (lf 7822338320538517733428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 6789149491433807593480) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521933496)) (node (node (lf 12013723795) (lf 1135023662652096579) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 138555109113920) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 8781397854696597929998) (lf 942147) (lf 942147)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 954873077803057192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1130531058946473992) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 11140792358) (lf 15638257865) (lf 15638257865)) (lf 3539279)) (node (node (lf 61026049777679) (lf 1135001672419639340) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1130511270958104632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16309182643) (lf 98966985670696))) (node (node (node (lf 13355835527) (lf 116553870237760) (lf 13355835527) (lf 13355835527)) (node (lf 9076626847213796245654) (lf 963870381587300406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 1044909887320686600) (lf 761931) (lf 761931)) (lf 1139548161054703836)) (node (node (lf 1237015) (lf 138549404860512) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 9371909869724328706120) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 7674593213570546450452) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 127005875364007) (lf 136353803845672) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 1130531059214909452) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 130854232637496) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3318163)) (node (node (lf 1425580) (lf 819750796135940142) (lf 1425580) (lf 1425580)) (node (lf 6510223437) (lf 1130538759554515012) (lf 6510223437) (lf 6510223437)) (lf 136905641205973) (lf 783720904101576748)))) (node (node (node (node (lf 1597575) (lf 107214061436974) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337380) (lf 9371864819434403758126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 138004547862616) (lf 46734814781461) (lf 46734814781461)) (lf 13798732086116386390102)) (node (node (lf 1155085) (lf 954873085252239432) (lf 1155085) (lf 1155085)) (node (lf 516139) (lf 136351656443958) (lf 516139) (lf 516139)) (node (lf 794717) (lf 8560117989505461846028) (lf 794717) (lf 794717)) (lf 3219847)) (node (node (lf 12416376969) (lf 136350984929320) (lf 12416376969) (lf 12416376969)) (node (lf 97926681115941660810297348) (lf 963886874932985940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 7674737329858134196246) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 1400875) (lf 9371756731943835041836) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 137998642118676) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 15838576728) (lf 7449960495) (lf 7449960495)) (lf 3342701))) (node (node (node (lf 4630683653) (lf 98966986031156) (lf 4630683653) (lf 4630683653)) (node (lf 6936804533563976614036) (lf 1116992775226048564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 16846323828) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 135805189939383)) (node (node (lf 11745222795) (lf 1144026463994478659) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 963886874261880896) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 8559964868217642598414) (lf 1040479) (lf 1040479)) (lf 3326217)) (node (node (lf 122058542596238) (lf 100062001020968) (lf 122058542596238) (lf 122058542596238)) (node (lf 5839069255) (lf 139654620758112) (lf 5839069255) (lf 5839069255)) (node (lf 16577781959) (lf 11006574628) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 11068532865973856010252) (lf 9371846803936382615596) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939107644646129676) (lf 16845553686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958121) (lf 3441021))) (node (node (node (lf 2617319431) (lf 107214598307894) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957911) (lf 954862083492184116) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 7674674271766769500168) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905574121656)) (node (node (lf 3556941843) (lf 117654187327523) (lf 3556941843) (lf 3556941843)) (node (lf 4362592303) (lf 918844281589432392) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 7674674275065304383502) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 810742502000967812) (lf 1135017065582231592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 1130538755527983112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016073) (lf 7674728341350577111096) (lf 16712016073) (lf 16712016073)) (lf 3539285)) (node (node (lf 11142328850567594852366) (lf 9372080991117006307372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449747531) (lf 1130533261190987832) (lf 7449747531) (lf 7449747531)) (lf 68727329300533) (lf 109962102112296))) (node (node (node (lf 7305658333200028598407) (lf 117660831105088) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558581) (lf 1144014369366474806) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696389844770111562) (lf 134149546344456) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 9335178535360133824700)) (node (node (lf 14429642899) (lf 139648916504672) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011896) (lf 1135043458961997896) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 114359142055956) (lf 7315693637) (lf 7315693637)) (lf 3457325)) (node (node (lf 1035923583015338118) (lf 138555109113896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 16845471756) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 13154058308) (lf 139104127639757) (lf 139104127639757)) (lf 3490145)) (node (node (lf 7717969971) (lf 900815587818078254) (lf 7717969971) (lf 7717969971)) (node (lf 5436448841) (lf 138001997561926) (lf 5436448841) (lf 5436448841)) (lf 139104664461493) (lf 107213926957100))))) (node (node (node (node (node (lf 286727) (lf 94564442988588) (lf 286727) (lf 286727)) (node (lf 16308953267) (lf 136351119310894) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1130538759688732742) (lf 1728595) (lf 1728595)) (lf 9298276040563618382004)) (node (node (lf 9740205152082650513412) (lf 16644333632) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1405158271937331240) (lf 918834385984782390) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1827027) (lf 7674512144379207122956) (lf 1827027) (lf 1827027)) (lf 14093884496544902398014)) (node (node (lf 14429905047) (lf 139654620758083) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 9298113888429124780108) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 7305658333195195957270) (lf 15638241477) (lf 15638241477)) (lf 3522863)) (node (node (lf 57727112241189) (lf 7822203208151649861676) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 1130512367651176462) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 1044943972181147718) (lf 15906676909) (lf 15906676909)) (lf 3309923))) (node (node (node (lf 1597587) (lf 819754099167117364) (lf 1597587) (lf 1597587)) (node (lf 99517816152213) (lf 963865984212058158) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 1130533264412213352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204444672231)) (node (node (lf 5167751181) (lf 1135017065582231619) (lf 5167751181) (lf 5167751181)) (node (lf 1548467) (lf 954873077803057216) (lf 1548467) (lf 1548467)) (node (lf 1024093) (lf 108861046964236) (lf 1024093) (lf 1024093)) (lf 3293443)) (node (node (lf 101165137297544) (lf 136351119163432) (lf 101165137297544) (lf 101165137297544)) (node (lf 125908377215173) (lf 1144030862041153620) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 8560036937906308562980) (lf 7449927719) (lf 7449927719)) (lf 3440961)) (node (node (lf 15772000427) (lf 900814488306450476) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 1130538756333289492) (lf 15772246155) (lf 15772246155)) (node (lf 17114718443) (lf 135255768875116) (lf 17114718443) (lf 17114718443)) (lf 3228021))) (node (node (node (lf 13221568645) (lf 1135014320561684532) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424645268) (lf 136351521964084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 6789041405042750504968) (lf 65426780905495) (lf 65426780905495)) (lf 9372063017957162926262)) (node (node (lf 5435940873) (lf 116559172075604) (lf 5435940873) (lf 5435940873)) (node (lf 499765) (lf 117654187327552) (lf 499765) (lf 499765)) (node (lf 12986944728738600517712) (lf 90169483231246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522833)) (node (node (lf 417827) (lf 116553870213160) (lf 417827) (lf 417827)) (node (lf 127007083520135) (lf 1130485978969063432) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621353597059760200) (lf 9002839861568947552294) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3457353)) (node (node (lf 15906218149) (lf 9371864818334892130348) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 1130517866820010022) (lf 130306155323589) (lf 130306155323589)) (lf 1908945) (lf 3383707))) (node (node (node (lf 4765048839) (lf 109962102112320) (lf 4765048839) (lf 4765048839)) (node (lf 100617327796375) (lf 1135006070466150452) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 7674737322161552801800) (lf 48934106603593) (lf 48934106603593)) (lf 2056435)) (node (node (lf 14295408787) (lf 1135024762163740739) (lf 14295408787) (lf 14295408787)) (node (lf 12819292335) (lf 954873078608461896) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 8560181040999756775438) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 1368103) (lf 1135019264605519912) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1130494775330652172) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 936849883469054008) (lf 16040960235) (lf 16040960235)) (lf 3211609)) (node (node (lf 11745419407) (lf 810743596881182766) (lf 11745419407) (lf 11745419407)) (node (lf 7449698319) (lf 16845832248) (lf 7449698319) (lf 7449698319)) (lf 136905641320629) (lf 116553870237736)))) (node (node (node (node (lf 1138821) (lf 1144008874291871788) (lf 1138821) (lf 1138821)) (node (lf 29140480991253) (lf 900815589428756526) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 1130531063778312272) (lf 16309199059) (lf 16309199059)) (lf 2023543)) (node (node (lf 1006739467) (lf 138551552344128) (lf 1006739467) (lf 1006739467)) (node (lf 16711622837) (lf 954863183003811894) (lf 16711622837) (lf 16711622837)) (node (lf 2056403) (lf 6789140486433576091660) (lf 2056403) (lf 2056403)) (lf 1148555360443678910)) (node (node (lf 14429642887) (lf 1144052856904466556) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 9371909871923351961676) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8707610882799672016918) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 31338833158153) (lf 9297942734051098345516) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 16845488142) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590605) (lf 1044949469739286608) (lf 139104127590605) (lf 139104127590605)) (lf 3260777))) (node (node (node (lf 1409359877) (lf 918833290969448500) (lf 1409359877) (lf 1409359877)) (node (lf 134702859493557) (lf 1135002771931267118) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 16846225512) (lf 121510330671253) (lf 121510330671253)) (lf 136905775440055)) (node (node (lf 918828891447050372) (lf 963882483530252364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564843) (lf 1135017065582231616) (lf 1564843) (lf 1564843)) (node (lf 138553297895628) (lf 7305577264003856629774) (lf 138553297895628) (lf 138553297895628)) (lf 3514795)) (node (node (lf 156136825323532) (lf 918833285130780712) (lf 156136825323532) (lf 156136825323532)) (node (lf 125907840311429) (lf 136353803927638) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 8633859947400709554314) (lf 94564442964012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 1130511268676403222) (lf 59928551710733) (lf 59928551710733)) (lf 17114718383) (lf 3277175))) (node (node (node (lf 11074183301) (lf 918834384642531382) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508519) (lf 1117002670830846004) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 7305649318299359805448) (lf 135804116164807) (lf 135804116164807)) (lf 136905775456441)) (node (node (lf 149538950201352) (lf 136353669611587) (lf 149538950201352) (lf 149538950201352)) (node (lf 1024061) (lf 16643784768) (lf 1024061) (lf 1024061)) (node (lf 1585320401323098192) (lf 747675609374965774) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211543)) (node (node (lf 1466531) (lf 138546787123240) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 1130512367248523272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1621353597059530792) (lf 936839987864404006) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3359055)) (node (node (lf 8707709974640019669132) (lf 963864884700430380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1130537658029604902) (lf 130305886822541) (lf 130305886822541)) (lf 16443662547) (lf 3539327))) (node (node (node (lf 13355786375) (lf 112163272884288) (lf 13355786375) (lf 13355786375)) (node (lf 7010591510958326464662) (lf 9372080995515052818484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977352) (lf 936823495189987336) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 14020088513050138345532)) (node (node (lf 14295670933) (lf 16644333664) (lf 14295670933) (lf 14295670933)) (node (lf 17114325167) (lf 963880277863219272) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 108861181181966) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 88859811084653856798556166) (lf 136353669611560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1130517865075179532) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 9003056044246666379320) (lf 1941613) (lf 1941613)) (lf 3440987)) (node (node (lf 131403384938639) (lf 819750793988456494) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407022094) (lf 1130533261996294212) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 139104933028069) (lf 13087014952)))) (node (node (node (node (lf 1138823) (lf 107214061174830) (lf 1138823) (lf 1138823)) (node (lf 64325255864341) (lf 918829987938271278) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 1130538760359821392) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69826975162455)) (node (node (lf 11476787339) (lf 139651063988288) (lf 11476787339) (lf 11476787339)) (node (lf 499755) (lf 963870382258569270) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 7674593209172499939340) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 12416376981) (lf 900814488306286632) (lf 12416376981) (lf 12416376981)) (node (lf 97926681115943860034904130) (lf 1135043459230433356) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 91269531746326) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211577)) (node (node (lf 10920724715757726105608) (lf 810742497369554988) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1044945627757707400) (lf 1130511268542185492) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 134154378182736) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195245))) (node (node (node (lf 2483134469) (lf 963869287243235380) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460773) (lf 9372080992216517935150) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364884) (lf 1130537662861443182) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204310323415)) (node (node (lf 122891) (lf 136353132675139) (lf 122891) (lf 122891)) (node (lf 2056363) (lf 112156629106752) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 7305586271203111387150) (lf 8523620447) (lf 8523620447)) (lf 3211529)) (node (node (lf 1237135) (lf 1135006070465789992) (lf 1237135) (lf 1237135)) (node (lf 8412670170696942895236) (lf 1144050659156279382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 8560181053094384680996) (lf 16577847527) (lf 16577847527)) (lf 3260741)) (node (node (lf 11068316684945203691532) (lf 7527172396562072010796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 1130534358420930582) (lf 59928551661581) (lf 59928551661581)) (lf 16040960233) (lf 3375485))) (node (node (node (lf 1105927) (lf 100062001020963) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855654) (lf 918833286473154612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 7674593206973476683784) (lf 135804116066455) (lf 135804116066455)) (lf 136905708437688)) (node (node (lf 14161207443) (lf 1135023667417153620) (lf 14161207443) (lf 14161207443)) (node (lf 138551150149804) (lf 139654620758080) (lf 138551150149804) (lf 138551150149804)) (node (lf 106994141370981130044981282) (lf 9076545759876487626766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 88255274414891845003001860) (lf 963880277192015912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 1130533257969762312) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 9003056034351061729318) (lf 136904835915977) (lf 136904835915977)) (lf 3375445)) (node (node (lf 11142112669538808283150) (lf 1144008871808598060) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 1130512370469748792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9224480056519836713138) (lf 100066497314856))) (node (node (node (lf 11208417415) (lf 116561319460928) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 100062001102902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 9127526408) (lf 1007709) (lf 1007709)) (lf 1139548161054703804)) (node (node (lf 1252047976952643590) (lf 138546787385411) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1441187619047702584) (lf 136352864403528) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 101165002326036) (lf 7047258181) (lf 7047258181)) (lf 3244331)) (node (node (lf 127005338427527) (lf 16643784744) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 1130533258238197772) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484331) (lf 134152767569976) (lf 16980484331) (lf 16980484331)) (lf 3375457)) (node (node (lf 1466419) (lf 1116992774823395374) (lf 1466419) (lf 1466419)) (node (lf 663629) (lf 13154345028) (lf 663629) (lf 663629)) (lf 136905641205941) (lf 810742501865848876)))) (node (node (node (node (lf 1204363) (lf 136351120121902) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337364) (lf 954858784957300782) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 138004682096728) (lf 64327403610181) (lf 64327403610181)) (lf 13798700558169410289718)) (node (node (lf 106507) (lf 963880282359513160) (lf 106507) (lf 106507)) (node (lf 1007679) (lf 1135007169977778230) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 8781478918390379118604) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 1220745) (lf 1135001672419213352) (lf 1220745) (lf 1220745)) (node (lf 97926681115943859833552900) (lf 1117010369559838804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 108861718052886) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 3154485291) (lf 819749694476828716) (lf 3154485291) (lf 3154485291)) (node (lf 630859) (lf 1130531059751780372) (lf 630859) (lf 630859)) (node (lf 8523735143) (lf 15972810840) (lf 8523735143) (lf 8523735143)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 98962489499700) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759972) (lf 900818886352961588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 16846340214) (lf 1761367) (lf 1761367)) (lf 9372063017957968363734)) (node (node (lf 11745222791) (lf 1144026468625399884) (lf 11745222791) (lf 11745222791)) (node (lf 4362575917) (lf 116554675683392) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 8781325797102559870990) (lf 17114587351) (lf 17114587351)) (lf 3358987)) (node (node (lf 1335331) (lf 136351656099880) (lf 1335331) (lf 1335331)) (node (lf 6912925767) (lf 1144052852273938528) (lf 6912925767) (lf 6912925767)) (node (lf 16577781927) (lf 9003056033251550101540) (lf 16577781927) (lf 16577781927)) (lf 3211591)) (node (node (lf 11611234469) (lf 7896125292435443646508) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 16845668388) (lf 114912724082885) (lf 114912724082885)) (lf 1958097) (lf 3473789))) (node (node (node (lf 4764803079) (lf 1135007172595253302) (lf 4764803079) (lf 4764803079)) (node (lf 105015777091735) (lf 1117009267900710964) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 8560117987306438590472) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1024123)) (node (node (lf 3556941829) (lf 117654187327555) (lf 3556941829) (lf 3556941829)) (node (lf 8523358271) (lf 1117004871196311624) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 101164599672846) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 1026919682631049378) (lf 1144024264971190312) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852103) (lf 9127813128) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 107764488110136) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359063)) (node (node (lf 11142328850567594819598) (lf 6715425586424339398702) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747527) (lf 1130534360702631992) (lf 7449747527) (lf 7449747527)) (lf 68727329169461) (lf 109964249595944))) (node (node (node (lf 1122313) (lf 6442975267) (lf 1122313) (lf 1122313)) (node (lf 31339772813353) (lf 7896107283534492270646) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 6789041407241773760524) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 1237127) (lf 139646433230915) (lf 1237127) (lf 1237127)) (node (lf 565315) (lf 1144050658216755272) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9932832788) (lf 7852564549) (lf 7852564549)) (lf 3506477)) (node (node (lf 1035927981061849222) (lf 139654620758056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 1130485979371716622) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127639725) (lf 127556503011396) (lf 139104127639725) (lf 139104127639725)) (lf 3514795)) (node (node (lf 12282405043) (lf 918829986595995694) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 1130531063107223622) (lf 6510223437) (lf 6510223437)) (lf 139104664330421) (lf 900827139401121836))))))
set_option maxRecDepth 524288 in
private def p25060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x346c179840312891cce0898733026e33d218cc0e3063211b2680c7b50dbd33d6040808300ba017c02c805719963394657814b0302108429d853519d633d4673473380ae0a4c18480810106017402c8057001200043c98137199e32b4668842109ee33d418e8cd50e6614e434e83530ece10fc236475f8102020c02d805d19ea1d7c354841f076e34046898d0f0292013c28781c7047605923c9c3870dcb14cc68d46a98a3613dc00380010ebe1534053879302aa1aa43724dff8102020c02f805900ae052c0f481e719d632bc672842119ea339c29a817e9b8333546dbc42119e907960f281e1057133d6004800109ee146c7064753861e092402e805900fe015c6e08cf5080a37fc2e281371b6e1d4c1db8cd299eb0324040808300b6017402f80591972044c7048cf519c6079c6a54cf580ae00240008d1b0a3215042998cf51a9e35442108e0f89ee38362a68df50639382618780c90106017403f805707360e54299830906a610fc3a98cf51a9e381621080a51c09381e2368e01063937fe187805b00ba01fc02b87531a2d37de3d187689b830c3c12480c900b6017402f805900fe015c6e08cb9026e040c6fb8ce31bf30c241a64cb99972079c6844df7826e1d4c6664dc18102020c20181f30146245a6dbc30f0102020c02e805f00b201fc02b813702061d4c6658309070e0d4c66885191bed346e184834e934f052c705475382961d4a4c0c30913011d4e0bf85350a820e5a1d0cdc10ea5092e28e8df683470324040808300b6017402f805900ae092c17082db05c60b6412481a284b7079c65a41a3813a028c0d18a0b13fa205440b8985098602944ff825b064a0e846db87138cca060429d853f0d290e8609b80fb00520694389425b8742341412d8d1a930315041a741a3813a254426180a5034626024a1c53f02fd068e18384c3134e068c4a1894b0fb625141928df90d5604dc07d839d013600a24d3c307134e1fec4d789a9064a37e4355813701f60e7401481a9013526064c0813719c20c241d04df9827a079c6dbcd090702341a4c0c13d03ce34121d0c137020633841d08cc88f73052c0c0424b84960b6c064808100be0164355894a8e9f1d3c3e387768e270e9404d46d581ce03b401446b1895210d2355c4b5093a0fac389874e88f30c241a943ad86120e862a083528527052c12dc5410301092e040824b05b6252a125c24b07420eb423c847505c20b8c14f829b05260324041805b00ba017c02c8009000a000426387770ef21acc355870d0e9e1b543dc83ef13021ac40988e0f0ce213fc212831b0e621cdc34c86a50f3e1b2c2d280e30a46085c12d498188f20164064805f08ea092c26387770d661d3c1f78599075a0c3c040809d073a0b6c1718e0d157626043ccc5891c0d1d7e28d8df68d931f1c3a746af8e6e18563d186ca89a71eb43cc43199bfe1b22125c083075a134c18c8421052611d406482e305c211e423d83a10c2a092c35786b30da604c2357c05b00be016400480010e9e1d7c1f7844d08de1d943b386990d3a1e7c39985a509a20c6a30ac083075a134c18c8421074211ec23c8475053e0a6c149861509fa13fc6db86710f821abc36d81309b6f0a6c23c83ad09a6020c18c842108ea0e7418782db05c60b6414980c90102027402d805d00be016409886d30d661c343a7825b07de183c2cc868f1bf23822238c6630cf50c66004800108e2380418c461d8f6a1cca30ac08300b6017402f800900020c6c399869d0ece11bc30e861b0c2a36da705c54102fd134e1d083ad08f611e423a82930192020c02d805f09a6092c26587770ef21acc355875f0daa382a707c009000213f42ba831b0f321eb439a47ab8eee1e863e3875e89a7020c38984d28ec7377c3bc46ad8d5a1d4a37dc7bb0df51c4e359877709951a866dc87788c3b096c389844c89a70b84171829b00b6017402f80590e1a1d3c12d83ef0012000429185a50f3e1e8434c86a10e621eac18d831909a6119430e47138ec61dfc3894e0d85b2199426186929c1711347028421026138264c08abb1c0f12b41ec4e058012000418c8e0388da38063998dff8f6a1d9a6fec70b0f621b5a6dbc009000e000418d84d71b6e1cc26fdc6ab0daa04c26fcc6b112d22b642ca89b48d1f19943474df78012000427b831b0a9a37d639987b50f191ac60518dad019a11cc23a86c70d620faa6f9c2df05ca27f26f8c70b0f621ef26f7c4d90c8137b66d787c09bd714dc3204de981e20cb421e4de7829a053c15c46b18d621d526f2c66305aa165433e4dcf8cbe373a12cc2db04b1378e35686c3019937863928ddf8f761b526eecdd105e9376e39580cd0d8b1abc36246f58d321bd40d047098f761c226ecc30b061a124a6ebc0db0bb210da6eac1ff03460b4415c4dd3894e04c26e8cdb90e4927c616e82db13e109660fc82589b9f129c3364dcd8a220cda6e5c7b30dcd37263e78dc785ea1cb6358872c8e0f1ac43834dc58d321e0c26b4dc39b7a1a226e0c7a50f9536fe0ee8dbd8f961c163d287048e031f1c3804dbb881a10da6dcc7bb0f711f163e387c49b6f1ecc3c14db58f8a1f1c3914db385ba36c616082f901461cac0998daf8d5e1b6a6d6c0a3026636ae06686c18daa1eec36042fd896a132a17dc2fd05260bea6d4c49d058204c2267c3a307a1133626784730999) (q (ReplayFast.packedGroup 6 0x13fc20f831c88bf117c2438460930301ec4c04dc3881a11726e0c5cd0a2213ba6dbc4210639352e1838dcc9a3b094c68a46bb99da017c3c8808704ef1dd435d427584ea0ab413b4d178a0a19442af4cb7828232da68ac1431a1d344e0a1824f031605c4661854e9a231a442da4d0f8a42018c0b8434b86120d2a375c6eb1a1b1e8c368424780ea0d3a121c247054e090a685c07b1c15342608184c108b9341e6838a49059a264a683c2c3057a0afc4cd4d05890a11fc175869099eb18ac041460d8292012c0ae46078c1a13743034cf38cbe128c0538b870ae606ec3df86fd8f4a1bf2676c51f0a9933ae28a816499d310b42494ce7812a02aa672c5cd0c09338e173826e99c307743308dc299b7025405746479bce0ae42e982088c87190c271864699af052c0c0c53f0301335606081a5012a073a387c7b10e1d334e320863f04da116a668c26508b5333e20785d6999b05340d280289997093c0b84cc9803613ba662c30100ce0d0a370c6e10f531e8c3d446df829614ec27746b78dbe1ed435b4cc39b961e2a39ec73d0f661ad23adc7b10eb5330627786670ba2124a65fc2dd05e932f616082f686370bfc18d4cbb8f661cf249cc24f127105560a081548b9f199c2e74cb985fe13dc1b6831a8b9f173c2494cb7842613e401d8156996b13dc1b8854c99670a14373c6e70f661c52658c5ff0cf132be1cf8499077132b60818cab898204f2059c4c305e21a4a058c0b1001e02ca3b4c76909911a96254832107a517ee16e86a48bd317ec2f484ee970f0b342b9866e934f0b0c24d84b30f27132c3b4c2f90ea71df43bf872a8e73198c25585f10cf91aa62648423026119ee256867a8d3b198c33c867b0b9a142c277469b82920114289823302c50cce028833288a31adc005869d0d3509ae03c826a870f19943108691090e175a1a9c4cb0d120c663e28776801300240008e0684d70c2422b853d06a5099e177834c8497141c1984081829609840bf4007800e016c040805f1a3d020e175868e8103001c064805b00ba016402b80811a1232e40e1408180ba0204003805b1a2d0206003808100ae016402d808303871504094c14b02f9020e0f381e9197d020602b814b0a8205f40f380070102020c02d8059063204a465d826302420a346618cab12b6148c1c38381197a32d421084508253079c003854102960204041805b00b201fc02b87931a3632f41c0851b1976049c65a84510d52107c6588cc1009e144c11d8162800f032402f80590496001c09b8ce2800f092c02e805f1a9a092c02f805900ae052c09b800719d607a429d817c800f092c02f8059026e052c02b812908aa339c0be817909b20984135826719b6017c02c8b870102020c0898caf19ca36dc0e1800719c20ae46628753037e0582094c05f0496016409b8b87029604a4130826719b6079402f8059022632bc67281c30b8e339a0e1c0810106017c02c8db7000e338466287530a2a070a094c24b026e04a40a580810106017c02c80570226046c6ff8ce1127224fc0bf838d0a7e196a22ac14b0a6a05f2228c0090002383a125c4550192017402c845104951b2e25483d688a3115402c805d026e333c0898cad0d96114238cc5f90cb1114602c805d17020c24040808300ae1e4c228835319a2332429c8dc08d97115402c805d026e333c0898cad1702020c02b843f1c0a114466446a585860be20e1c1c302c11a5668087168b4b1a943b4846c88ab015c18c85410612041c1a943c5829605fa1a6c6650d29096e3d1871882530924064805b00ba017c02c80570252115412d8cb71996341a12dc24900b6017402c805704b6342465c829284b70c24124805b00ba016402b825b1a0a32cc5d58381069a0f1468d84d90a7214f46888d150b8a343c2d280c10276003c04c89a68b4b017402d80570f263434040808303a2169212dc05b00b2015c2a082930d96096a22ac2490192017402f805900ae115439c8ce31a96332e0f381a28e73115439c805d00be016409b8cca934f0cdc3c1c40d09251ce61248057029605e422a81e703a2016402f81e90e7233aa3a9c0810106017c02c805300a233140038cae8e73052c12480810106017c02c805702fe14fc29a8ced19ce16942e28ce8800f084c00380010a3613e439c445582520924064805d00b2015c3a9829304960924149813719922e04228c3810612346c1a684d909c2115422883c509260efc1d4800f06690f161e284048ea71d4c09480c900ba01643c1824a8f3f0e0c372478383a2017402c813719920e04040808300ba016402b87931a36334429c853d19aa335c2d285c519a51d7e399854c8ea7092418cc057134d0016002800106311ce62a681570e6734043c646cb8702346a34cc51500a60cd22d2c5230012001c27985610a9a1e2c34c87830f3e135c30985a48d671dd439c41298ea60924064805b00ba017c02b81290d6634741498d088d67032402e805f00ae1acc0d18d4a8d67032402e805900ae0a4c125c137199904a63a9824900b6017402f80570e6604a468381a3829605e2094c2490ea61ccc02d805d00ae0a4c3c98d0d1a1604a43af85bf1a2104a602b82490526016c02e8d0b0f26343427b81a30102020c03f8009000a00040938cf304f6108418e87370d4a1b2c07181f9014a04a412a824b0e1a3454359853d0e46) (ReplayFast.packedGroup 6 0x15ac0d74eb789d2136c3044eb58466058a759c053066d3ac66fa831a9d5f003c1d44ead83ce3842755c1d51c6d0f26283838d079110c60288430879301341e44e9d8a0e3a72754c23102c51e7e03d879e9d4b08547524ea780f21b92752c50102813a8e07782409d430e8c2b64e9f83fe09ca34ac69505093a761c183349d3706fc15c4e99807a084c0a04e9780c6093471d4e958a26058a399c03f06b605043998cec9d2711fc22e4e9181de36ea07ec0fd01b13a2e022806d1d153a3e28481609d1b108418e4e8b8a6a1424744c3c50252058c38f81609d0f14540b14e85808e0e3c0464e838a2a0582740c4f71cc139fe0e28160869f01bc1a74e7d882e110c2d2c5a50e8139ee022815c9cf301bc3724e7780de0e2c0464e75808e0e440464e7389f2153271bc521031a05ba1edc05d031a342a1eac3d509060f6a3dcc4f71c6e32ca0f7c1ef0a761ee25c3c1ef170d344e6898cb29ce31e3430e83f71971105e03284169cdf172c230861f0eda1cda681c4431a0539b626486bf0ef139ae29f81289cd3081c6674e67835613ba732cdf50a9d398e3c685469cc31cbc72fcdf50a8d39761d88cb89cb710842364e5989e6151a72bc53908f1388e0318e229cab1bdc3694e019c020c5a729c4f702e13946244809a81d303a406c4cb3807232ca727c4ff0639157e298864f0abd3936020808c9c9701b40464e398a62192c7184e2d840a03626f4c435091a0f4a6e0c06d195d154614682748a9f1544268854e886310c46a54db780de37e23ddc06f0f7536b6322863f05d23456261813c9a2737d46694cf399a613dc01e878d0c3a0c72669c4f70a95330e1e78e0a99670ecc65c4cb184921922657c1e9170f14ec094400b8c2a002a3e3c54106a11eee29983508d53127435440d79bb2035a3d9c53f19a505e603881788f63148468946bb86d21aea3d7c2cb1b591eb62908cc28f4b017465947a3831634523c4c2cd19e51c4e0a587128f0f19a424943c9860e0f223c2c3651c711dfe1838dc08efb019c71647758cbe2e1a3b9c66319611dc61fa8cae8ce312a46f441578cbe19c20a0c14102ad0c5e17f8316863f0bfc18f425984fa09621a1c301068505be0a1816e8d0b1984342468b8cc21a2a343c6610d0d1a0e33086828cdb197c336466f8cbe19ba344c6610d111cbe1b88db68dbb1cbc36e46c78e5e1b1a390c77f0ef91a8e39086a28d7b1c8435e46a78eea1a9a3a1c7750e851d363d2874c8e8f1e943a346f18f4a1bc2361c7a50d851c2e3d8870a8d7f1eec35f42a38f760a8a3a5c7bb0e951bde3e386f681271f1c049470d8f8e1c323b6c7a30f5d06863d681a08d2f1ecc34b44d78f12135a3b5c78709ad1c763c284d688fb1dcc23e46f98ee211f237bc76b08f91afe3b6847c85471c7415141a18dee0682351c6f90341024e35f809280171a8c005469f8d3e002a34bc69700151a9e353800a9c17019c7054e1586ce3852123c309048d33ae0a48cea999f199c667467b8cc619ea65bc191196d0cce183833284970c1c125408180ee02022ebc6670bad06be0a681ae8d1b199434646918cca1a42349c6650d2505ee0a5817a87530c2c1d44165829205920b1c14902c5057e0a4815e82c305240b04339860e0ce22b6c6690ad919e633186788cef198c33b46758cc619d21a8c30906a108260a7820882bb05240ae467d8cc619f26e7c2cf1b9d0cd6183833486630c1c198426d80ee09b222bc53d08ad382603b8e0888ab01cc22a40b38cca02ca149c07b05251a6618386989bcb12b46f243c987920cd20bcc14b020205e2724c3711c7905c62908143128605c2723c22b057105f6036814b03ce05f2722c6310cb1343e1c28d1a8dd7018c0a18e1d0dd6343a721c53d1a3539060378d1a9b6f00f46db4dd58a72346a38fc2e71ba91b6e36d82a30efe1c7a71fc06d02fd1bbe39086ee9c47062c7114e3d807a32d46fa8db69987062c295894399861532136c14b04da250a0bfc14b02fd1d663dd87589b6f0bfc27b8db699d300cc043476f9bc20bca20bc3010edd035e2e7849301ae105a217c42f19d10c7617f831c9c77050c0b84e2382861484711418180ee052c13681809c7313d4676426182960982685c02f010d1dbe22183428ec311f43b087b10edd09861308d0a82ff14fc0bf43ad80f60eb271bcdf519d9113e229844e88af0c2403c845706a11ed6254843686a712dc1a947978f6a1e5a659c189049e32cc295471b8f8e1c6c15146d18da21e8c35c4e3581a6108401e80e29c670b441224e318b9a18fa717c2d3047938b61268e0a869f0c24299838b069d38ae0a58d0a887b18c413a44398872120421e4e2180ce3882714c63108bd0cde18383369c4f137431f4e25807a1084069831d01f21cc4366c7b30d99388e12681709c43381c1e7852b828614aa70fc5610ae9387606980f888ab079c22a43cf879e1d0a70dc05d010d386602d8086879b0f341e18492889f113c2494e178c4213ba70ac05f1c0d384e29983830a0e157a708c0950181332e0a1805d0a5714ac665417f84c605fa707c1ab0571383601984609c17050c29681709c1314d40404e07860214a422083429c0b01440934dff8e861dd43c885469a2b14841268d15198637fa0e0c1c903820ae21e7c7750dd902be0e583cf015d37fe279854c9b9b32ec3c5446185fe))) (q (ReplayFast.packedGroup 6 0x15b224fc49f16793f5e13d82fa9cff012c73f4fd5817607727e9c48d07a13efe06d84389f5303bc21c449f967e2b4c161828f093e15bc7df84a70cde1f043e18daf0e5a25ec2ae890111fa00d455086591f523e4c58a4fd185b63f3e17c8fcd8e4a3f066ef8fc49da718942d6449f95a60a3c4bd849f0aba19643078ed315420b6c01a82810e461c943868ddf1f823f2e4eb8fc5894e3c927e0c2d11dd607dc12b816903e628c2769c49f0aba1964161890111fa07fc31284a71da6275c0518f251b661b646ef86dd14621bf439287c305f21dd414e8b15036e054411f8fc505523ed42d68ea09da707fc168823f02b63f0224fc55d058617642fb85e7093e1f0c39685fb1da628c27e4c1ff1f8f04041394fc58646145a7e1c32108713f06168890111fa07fc7da8eeb0cd21c9438f85fb14613efe161890111fa17e42fb85e7093e2c9c3e087c31b5e1cb42fd82f914620b6416d8aa103fe3ef4334871f1f4a275a7dec4ef1f6a3eee0ba82709f73036c6e9449f8bb217e424f866c9f6f05440dc4fb58c4a18bc2774fb383ba3e2e38087229da7240447e85ad1da5127e24f8b269da717240f983f30806275c58a80a70ae60e7c76945ad8b5216b427743538cc20d4a7b9c37d1f150f3e29683ce9eaf14847b94f5380ba3d4a689c3671ead1cce28187328f730d843dc436d86da344a729c3711ca53ec628d8e589f1314047c44f1385d63c4a7a0c3f51e81338625e8ce09d87062c76143db86fa0f6a755c05d1d553a3601e8e8c815f013405746a3828a1a8a37ac1450de906860a281a09e9b0b2c7a64edf85c63b7a7ccc2d31f313e5e1678f969d5b01cc7564ec980ce3b2277bc49f1ded3ebe1b98e0c9c9f00f47274f09859a3c22741c0531d051f1e03d87c699d7014c6754f4d894a3d327d6c4a505ee37847a64eeb859e129c6ef8db902623bac6e74fab85a603bc2ff82409dbf12ec76f4fa98c4a18bc7a54fa7857e0bca7d2c4a11e493e4e2528f929f4712dc2644fa1896612742644b738b5e02ca047cb73092500d614082fa8017023c01a800a86330c643434f9f89860bc43484f9d88fe121c777c5f91ddd3e6e08082e904dd3e662f986769f2f129c0994f958b2a19ea7c9c0a502653e4617785af0d1d385e3138e169a2b0bc426180b30d2216ac70b43cb85e234521e0c3c10796124a7c7c03309ee1aea7c6c03109f21aea71bc05d1c6d3e2e27b8e5f1c1939e61c88e789ca7062c72943cf882e0f3c74b454f84ee1e442a74f89843205024a1c94302dd3e1e12681709f0b17c433c4cc9803a332274cc5031d313e0e27b831a9f030e041e38698839b012c0e64f7f80a63c427bec7a90bc13dee31d8278839b143c0e681609ef30e4c0464f11838e3c4275ac5131d693dde03a83989eeb3ad40b18231086d3dce279818d0a953dc625382cf0cdd070e03d81c29de7129c7794f6f80f6150413084791edb05fc22e40e38dba1f0c337400b8016038a7b5c62908b13d662868047071e3d627b4c28d1ecf041c31882729ecb0e147624f638bc6175a7b0c01509dd3d7e02f83429ebb0c1c18483969eb714742a64f59878e0cd27abc05f1eab063c0434f538312021a7a8c4e10b2d1cf6220873c9e9f0edc1ba831a8ee712ac16987728b4b11042d28e069e9b02a40994f4b8af216142774f49861a0c2422d4f47898218c4088845c8e4f0bdc387c70f0e4d043e33485690925042e085810f00513d1625b8661093a1afa7a1c40d08693d0624c83ba9e7f160c2bb84ee9e7b17ac2fe84ee99c3067c05d8ce09e7712cc25b8acc9e73138c26c86089e6f0e6c1ca853308f1338617285a319c13cd624e8f249e671274792876309913cc61fd84b51e5f12747928f2d8ec6132a795c4cd019a3ca636387809e4f021406841bd891a122422e41b9837a0a5c0dc4f258596028c0994f2386de0db463c4d7f9af631941bd8d7e9da7128c7698f089e4318a425f86909e3f16241e84f1d88121bda78dc5af1e353c4e31d8f129507293c13e8a829e370bbc3494f198b46077217ac2f51e2f36d43434dbf8b4636fc3454f158a7e05ea781c07303451ef678187bc9e27041c1394f118a1e0582383c1dd0e0e0fb2775c0db1dd5057e287815e9e1f18ac3484f0d8e020772785c2e30d0d3c262b984a302ad1dd625187749be3177c6f84f078b5e33d21ddc39f07753c162f986789e071d6c215417382e6338a780c6a70ed53bfe2c3857b09dd3bf62ec8dce9df70b7c3434ef9850632fa77bc2c90bbe19b277ac28305e93bce17a8dd10cdd3bc621b848d07ad3bbe07784369be30b246f8866c81b3104406c475d8dba1d72776c40d08b53bae2ec82409dd305a412b4ee7873e0fb2772c58b08e113163e0872109893b8e29e834a9dc3168c3444df19be2087a1d0c68907420fb276fc6190d0d3b6e76d83b89dbb038409a47078e0e1d5276dc74d0db13b6629e8e409daf183c3434ed58a26057a769c7bf0e9a0eea768c04f02b93b3e284815e9d9b01e46fc473d80ba0d9c29680870e7a0d0a701c421007a380c18e4ecb8a121eee022816087170e2c3dd46959d4a085434a4ec98a5a05ba0f7c07303dd3b1e151870303b93b1603a8dd49c9f10947274b8780e62e1a761c52119693b0639182f89d6714547594ebf82521c7c1e24ebd809e144c11d81629d77145402983389d73) (q (ReplayFast.packedGroup 6 0x21417987230e4a1ca43808ddf0d861bc40ef8f93019e06642cc8b1507e6150c82841fb8aba19620e9c1d3200a0b0c04841d38bf61c946ef82c31f7217ec3928db903a602d4168880903f63bf41208243055a0544656900d0bf61ca437887251bbe1c8c3e28edf12e63e5c14081690186065a0fdc5fb0e521bc43928db90cd6082c24f8fe51b9e05442ec824283a7401416181d301230be425382d103621c942b88ddf1b723e5c7c98dcf0cde024427d879c83a70b0c2fd87251bbe3ee42fd87290de21b0c3928db90e461f14168880903a63bf40fd824104860ab40a88fe52046167476f897302d23f3a811ccad0206049c801c06901193f3e577897305023f3a7f2caa115f625ec14081691f9f02140cb41d38bf61c946dc87230f8a0b44802866b041606fc0e9855d1dfa196430785a30d09074e2fd90050586415c66f81371e0634646a48fcf03a615c27e7c7230f8a1a141298a9c9f830b0c83082f890bb41046e94809816619ac105867f037e166442e880903fe3e6c0808167079602d48338f8b85ba077c7c585fa9013401442e82c3101202ec7e7898a9a231c9417c480990ba19ac105867f037e419c05982f1200a21742d585a70b3241148158d111f822022688d06d20892176168885d03fe088a42ec0b30b56169c335820b0cfe06fc33284c305e23f9442e8a0f200628b43148d10a007129c1fc881d05e20b443328de7098616ac2d385990586289c19e84b907de1d446ef813101b6400c688906b1c2d400e16890691dd53f9617882d10cca379c05984c30b56169c05a8ff7027a32b4810902301f63f94101906920d613ba7f2c2d1057208f40ac8ccc90bb0bc433290050b56169c2cc82c310ba32b417c8ec185a2379c39187250e02377c0ee819d0572080c8018fe52099217680282c31d820bc416886651bce130c80285ab0b4e166438081dd033a0ae410190691a22183c42e84ef20db17dc2ac865c90bb217481987eea0d7056c2fb8242a0d3080c2d586451f3d419e4c58a0f20cb129c831c3f90f5d41867758724a0bf3f144e7505d9f8a268a82dc0fb01b1415622b812687d70fe419e83eaa0933f144dd50338e1a1c040b4828120a93c0605d8a2c8f3b1594351879d0ae9167654083f9019e021449e45718e4a1c8c32f8eeb03ee1c6a1eec4a7059e412c09841fd817e40ca0fdc15901d6090a0b6cd531a4209346b5409381760b840cf82cd0cbe129c05187af1f8a1b4c36c87010e361b0c37e81d703ba07ec0fe80cb037606dc293816d0b3a0f742b8803101263c02389cf9b02024122111c2eb0cca3e6c08082b90796069403980c083b306fc11181d90e26127a825cded1b9d1c4e4408885159e157432e865b0bee385c2d380b2837f088c0ec849f0e26412c0df50598dfa1b62828c58d0b91404605a83ca837f41440df90050586404417c505792ee0a0454e50559dd20a840eb50539f262a1a2dccf93142d06fe178866505a2379c82880b31f3e169c2d585bd0b7216fc82982030b9a0ae40df823ea0a7191465682d12006056c74d50518aba197482882d103e941467cf8629016616ac178902b0bee169c66484790aba130c3328de720021dfc09e8119072d413e40484ef033e2072826c2d10b0e056c0e75001816616ac2d38d1519924002825c1ff1f360bac08082730c7241261e5904780e604a2822ca2d13a60b747e0c19f1f81410e0f98fd193a60b0c7e88a9ca083378417c503f8e4a0bea81ec32107a940ee12190399d0610e2389cb73093d06060c0871300e60f2a0f7c1ef0e2640de03b813c9f8307747e08702a06b0c8c7f94e6785660aa47335033817a00a2818c2030bad40be11f8241009e0582816c2db05f12026402880909dd40ae10185e7070d40a633790279fba1f0a812c26d03e1408e26180ff02794086261811302793f4e25483211fa610ca071c2cd094e038c7e2501f8e9a0eea80ec099012a0f4a80dc5d904891e2631c8788a0333fcc006804708f20e62362c6c50e55088e24f81d904462dcc0fa501787460e940d75015a0220bea733cde71cce0ae2809c04b1d1d40463928ddf201f3f144e9500d817627d2802c2dd2009402e03983c4a013378417d42238446401e2dc80b2a00b0b6c4fa5003999213bc800c02301813ffe183830907253ff67c98b029ff7137426c8644844702cc0f985bd0b7e0b4433284c305e2088c08d8e9b02793fe603b87129fef02ec40e4f7782320e6274dccd51eee01a466a422385a2088c74d45d18ba213ba7fac06907953fce1cd839300de11e27f8c06d03453fbe19083d09fdb025c0d74feb84460ae27eac5990b67130c346426784ce16cc27741d9893e3f540ec8a648f1318d427741d983b2299a1ddc3f70775076652282c3148a1e242ae8b7313ce196c307862b147624cc0b4828105e61c8c380870d03b13fa60d38ea09fab299c24f8fd514c9377616d8ddc9fcf373c06d85d908713f367e682fa9fcb02747cb4fe385ee3f863928fdf9bbe3e4a7eaca4505863f522d8c5b11d413f56522827b0f123f7c17989970e461c045b989e7033e3f540594fdf948a1e2413d82f30e461c043868f9f0c1e18ac51d81f313ce24cc0b481d984ae0a840ec859901653f562cc8fd48f130b745b989e6893f127c534477585861dd43c487c3053a3f7639682f89fb70ba415c4fd9834e) (ReplayFast.packedGroup 6 0xa4e08c845a83473c5414981a300ee117a3dfcc53030e31e238fc0bb03bd17ae6e98dcf01b6406a2cec4a91de1060626182f1030106fe0df8a9e83af0b0c33641298c760d32048c2c103ae0b7c2f5827b051e32f43928ddf0f7e024409481d70bd609ec14784ad05be32f43928ddf05a6162433e85ff0b3917ae09481d7012219ec16082df05f217ac392467b85a616e22cec59d1e4a274a2f5cddf05823c0433d412981223f2c09485eb04f60bec3928ddf05821efa2f5c09105a63e522cec4a11645088e6fd872482530244094822303fe162c169866302023e6c174827302960ae429f81a71d7e00740398f3d027a11fc33e4223a0ae03bc06d82fb0e4a377c1608b23094204c2094c0910cc6088c38f809105a6088c0ff82410bfa17ac3318128844707cc2ce41ef9bc232fa0eec2c11fc5024604882c103ae0b7c111809103de077416081d705be410478145798af23a82644c41d19113c0e4ea828f1f263e945898b250bf210e4121867106560582770c5f91daf03bc12141ef83e607ba688c5370c9107be16881dd051e024447c88f503de07fc76b41ef8122075c16f81ef0582088e8208f2683df0b040eb82df05f202440ee82c10e4a377c7c98b130e521bc454f828f044604cc2508b250bf23f0c0f78af9010a25e2111ca9f12f20a040df82231e06099e0618c6284472a7c4bc81bf05023fc46a441ef848605444bc81bf0502065a0eec0911675075e0eb81dd04463eac13389d7057e0b4c2f9828f014607bc3928d11154207fc120823f1e02054436c86fd036e0a7417c4d11851e17cc13389d703de1c9415f902c83df028c15f82d31bbe1bec7708f0103dd099e2f982d30cf211fc78d422383ba075c1478091167e0bbc13381ff044516c62ae839884cf024454f82db03ba2cfc0eb82c11f5634444ea80a311f223d41478ddf0df63c047c98fa51e4a2c4c59284950bf23e7421c8437048614542078151037206dc2b7819d0b62385c1334fab83e607760eb828f012207740ff8fad0be60b4c7d5824101b63f445188b2705820b74250904102613f463158d050cf13eb659f82eb044718ac7e341dda00a075c7d685f305a60774518822313ae067c05182c105f236cc39284950df619f42b781ba84470b042f98de51e122c520eecfad03ae17cc16986791fa23e64802828f0122088c2c18ee10da61c040ee8f9f05e240843108de7200107767cc85770b0617cc169867908fe090c1208149055a080c34886930c4e385c2cc904f103a3fdc0ee4fd19f5a075c7e5c58b1f313eb680281d701222cfc5178fad13aa067c05182c1051e0be46d987250942377c37d8b251e0206dc2fc900c9f6f41b468a4fad81222a7c80282c11f5a3c9c6ef872505e60a044bc4fad81220a3c83588f911ea345605985a71a293c9e06d80ef0262128459243fd87fa3c9a781ccdf1e0635227c5c2c105ba3c268208f928d3b376434e467b9bbe3b841608f930df60b4c33d89c10bfe028c0f74f0181b603bc098812d0942028c4e44ee1895a12ac33d41ef8cfa090c2b78fb6830306040f785b29d833f8417d41d79dc20a2476081d6844719943318b3e83af3b840ff822303ae198c1698fab1e020bac08080b305720f2c2d38fec83af088c0488ee103fe0b040eb42239dc207fc16882230cc6162c33b85eb0bfa04a2111c2d101223b840ff8223167d3c0651889d7164e12846d941d7967e28bc4ea82dd033e0be4391870102023e6c1e58167016a075a094c1011f360ba415c82730a7e069c66481289dc31674760cb73167920261608fac8cf70b047fe8f931f4a27022dcc5890cf51676802809116760b0416982f90ee61c945918ddf1f4a1efc7ca89d28ae30b047c941bf92f205a45174199897a3b82048c09103320a3c0df8289208506fe13d8289051e16e416182df05ee1ca43618f0112ee0b0c2b881bf0b391efe7c98b108b730a3c13d82c305be0bdc3928ddf051225dc3df90530b7202ec0df47bf851e09ec16182df05ee1c946ef828912ee100c5168f970f7e030c062812518e51efe54e81bf82d2168c7c5419981220a3c0cc827b202906660f9866b041606fc048828905861efc8028a3115f62a840cc897a8f7f02cc1788665058609ec144900505e616642d385ab02360f2c05a8ec10ae3401449289f50ae2283a0e9c7bf1e11024604882c31f960b7c0e981ff05f21c8c3e282e7020220227e7c481091a0f620e9cfcb05be074c04882c305f21c946dc8efd05be0b0c17c87251bbe1c8c3e2905d1dbe417c1768cad016a12f4343860f1fa207ec7e78fe50ae30fe42b8500f81de080482d500d82a2090a7e7c2c31502412416d90409f9719ac10581bf03a602447e7900d15f625ec7e589d7010a1b6405186c307f20342806c5af19ea04041e580b51fca2bdc042900f0db21b0c1fc80ce9fcb246c83289589f9f2dcc4bd8aa11f96378401a4fc182320f2a76bc9731f81202613984bd1dad1e763378ded1f2d074e0f980919012074c048879d05860b7c17c87230f8a07fc1748f9b020209cc307853f0d0e12c4823813c8f3b28c42fd87251bbe3f2a048c80905861e7451882df01211e763ce81d29f830ba408082731f6a3ee633481a7057125ce168815b0bee08fa3cec2dd05a207fc7e041d383a607d22b8c281010a0bcc24fc6c5019d066605d828102d2)))) (q (q (ReplayFast.packedGroup 6 0x42ae0cf82c5054542462d190909f2b0b547ca506583f20b6c77e870f04ad374e8328dd28e4f09f4393421f858e087c82f50a981320ea2853c01f00320302852c6291b85428e06d843aa143142c1ec509f8c76370a2eac5d5082a082210ec1f90439372616f8dc8a13b0b0417c463d820212b4260840d1b8618f424983a30bd13c261608f08a13717c46f250739ba6373c06d9072a133377c82f4deda0be37b477b5097859e1f243e78dc7a09e371a84ac2c705f1424e318865a9f0b12ac7c25091873e0fdc1f6421f81c2087a847c0c1027942362c48674a117186412c50898982370a843c2db05be2a826edcddb05f542160809010a107163c70b4713860e0c2c38987988b1f12b42c7508182020f2a83fc5cd0c81163e2c7907d8bde19d2094c2eb025141ee29984eea0f317c433a5077801a0302824c2e9209141d62e68f390c81083e10781b6a0e717646dd50718e063c62837c27d1541413e167904e9d730b747d341ed83da3ae2106c2a1041a06da835c50902c5077e10385e5199d076e0ef829d03b540f6201903ca0d3415c24686a48e4f1c9c12c5067808a049a832c2191b9d418e2fa865ca0c316f4059505f858e128407081309be3129c0708df0a0bb1304081840d0c1e1172743c0531d0d414e36b870b0435413e6ef8db91ba6085c6e74ffd9aca337c1f48d749fc30b0c6e8cdd105e537f66fe8a3b050629da6fec27f0502291210fcdfd043d3e762fa84ee82af129c16781571f2d3a560258e9499bb170432d4c5d8042004c05643fd861a0c1c21942d9953a2cf430c8b2e8127326c62e80c319b902460488fe10122252c16c89af0146024c16987730b722adc7fe86d90d862b3c1fe85f3208a2aaa75fc241009e08fa389c023002a02aa341c2d30bfe12ac33e43e3823e0f8a2d8c0411c9503c619680f10d610f9e25483d9091a10ea1f1d053008a08f2049cebf0e26197c04983e305ce07fc16c828b1fb6041404881011f3626bc563827302ea079c25c8fc5094e252c307862b08f204f436986dd15a616c47ce87c5157e1a0c20483e708f93c9e0c58c5a9dfb0b6c17943e381222b3c0488ad105b226bc1f180931f8a1b4c36e87c50f860a3c53b8b7312962b4c04282e3155612f43438efd0c1e07ea1f1c09316e6024453b8ad115a60b6404889af012612f417182ed01463f1479386d30db202d43e286c3195a034456383e3209d416e27484e10c894166206905786421ac26e4cdc90d11414e11e8dbf02c116c625380a31e4e1ebc03f808507e616c4555505185c612f4827c6190d1541360ff85f70bce3ef2707c6691c1d043620684a9064210ca084c10d021200a280fc0490096090a782c2d31e091e0e25487829d73025c75c4def8b9a37bc3014093812602447f05017857e0be22e7c5cf0c053f6e1748f66916322c445a80289e1f0bac7874dbf847a144c120487f83fe3f6a379c23f0a1e40ba2b9c4bd1b7d07660538573037106ee80b82b881271bcc04982d303b21dcc33b86790ade12b482682cb0146067c7fe905903751bce0ec809305a619e424a86770ade16e43b982d91316285c0518ffd203e1b62049c09101250b3616f82f883330b940cc41f79b5e1bca049c1d905b22b4450289af0cbe0b347e280a3033e1b4c36c86fd036e054412181f7047e0a945678fc50da61c040cf888310fe044c0498f1914ee2b4c315827283ef07dc0ff871b05c229da822c55d0cb907660ec85ff05a616e4827904d0596028c0cf8ffd0db21bf40dd856f01220b4c23884950b722adc05d9044a09f0244502504d85b202444d74dd19ba2373a0ecc2d9041602445688a05135e129c7e286d30e0241340ec8aab0176418a826c9af140a412e0cf8f1985ca02ec78c50498982044409e50478a7a1902822c3f70f5d3ff61658fa51ff9114622880869fdb412c7e241578dba055a62ccfed0571315628585050b91312e62a8c4b03223162821c5ab0d1d15e62d38578a063123c24284349d630edc7584c478192311a815c4c31bb13f962978fe4a0470fdc810c0bb01991b0636080d08743061464b4173897a0e82082c10502e51a763318f9f0166130c29b869c85b30b647e5871381222b3a2fec2d10bfa164433b412f814a04ba16cc71305da0b6280dc2cf1f250b6638982f105b1405680a86dd0f863bf280ac0db1b7b0b3c6e942d981221c4c1748a77140a0b644a581691b7a2b4a806c5530cb5400620986230bce40c27fbc1a10d3d1c4e0f987129feb01ac7fa45eb859e17aa781c09d1e051e7616784a70f39055e3e181569fcb14c41a6471381221c4c7f0c28f159d1efe3df8c5a9fa32f9c6178191177d3ede0ca8b609f5b14fc823426784ce328a7d5c5310c813c9e7cb86c101953c6e5b0818917a5089e11382b88f971c34369471f823209ca389c091140a1c7c0ff81011f3609cc0b3860f0a7e1c4c569868585ca1a1238fc0911296281453b87cb012205a478d8ad301223afc16782e10e3e1a1438186191bbe2b1c6e9810301b6049a78dc091110222147db8ace8f97024450287cb1e351a162d186849e3702445698a7705c2252c0b48dbd8e3e36f40cc4f039b5e3e5a3e5c091110222145678d15023e41aa342c6850f961c1438f4f018d86033a75fc09115a137ee03683c4997f18ac7cf4cbd883e357a38fc5a30e3d128e25183b50cdd) (q (ReplayFast.packedGroup 6 0x2543258c7d18da1e7c22b8c5b1892018c12685c70b8616f47008c7b197a149c629821503060a143738e3a815f02bc1af83670b8e31ca057cc7706c60f0a005c00b18ee0d746be400b86b20d9c63240038006002c2e38037806e35f41ab8d92806f0cec1af91248017000c0058d791b120dac2e39124801714c41aa8e4080070d5400183830ab20cd419b80950c9639dc7258e75200635346778d8d194e015c0358d1f049a002c76580f9006e060c34a400b812a09340a18ca709521564325858d0016060c07c906b0b8e02ba005cd8d0016058c07c80370d29002e20c820b05a203bc8858cf90fb2034c005438380060f2473b83f91b0905563eb87db04fa1f5207cce791a71000e1aa8559012a193c3258383079210b41af8d9702aa000c65e8d3a80070f2407c8e4b1cea01ac690816d0886000a216c3c91b2616f41ef8d9e8787171c6c9438386aa156419a83370c96171c25485c3023e3bc207cc1831c96354a001c06518320a1438b87151a02372c366877d01f2354c0018e8b1d4a34ea0aac20b02c64442057c3d7091a3bba04ac64f1ada1cec04a80af18c639e46b2835f225102be1bc9128812b193c04a8c63224e193c39d809518c639e46b285591ada192c6bb839119ee0c1c298815500da02ba0aace7d0a5a14946a48d75029637ec7698e6a815f35242968e7c812b193c04a8ca3019244a204ac64f0e760f246b5804d1ada357c68c83831aca110c3258d77018e337c22a80951a9202bc6628d730e7e13ec6808cbd19ce34d40d88031030a05521c1c64f225214c4325864f0ab21cec6af838300fe381474e83f31b760cdc5f3842d0786114c217442d8e7615641c1864b0c9e01fc6af8e05066e14c474e8dbb085a12a45f38e010782114e229834a9c03156429883d71dc61b941d18623199136ee03f8e05066e12a46dd834a99ef1064211833700a233da6afc73b0c9e357c6b2838308ad357e32785c71c0235aa65ec1c51d051cee3278d5f1ada192c6bb8cbd18c63ebc39d86bd0066447c2e38d6b2256346402d8087018e032466f8ca308aa35240c28d3520270714809512b8c9e171c6b58cbd225609ac1ca47618ec21132895c4571aca38062de83df1ae932f688f864b0c9e35b465e8d5f1aee3804894c5c71ad5380689484ff0b8635cc1d88e00998b14b46625129887e0e2c6b28443224f046468c511f8c9e357c6b6853106aa447a892cd7b06b23612370c6e10281217606d82df05862172891d0411b5144862328fa09e2f0b7c25d8f1721bd32f665e8d76a1e312dc8788efaa23f0d641b98c631c823592637cd3b18de063c6b3511d876e06d44ca511b891a120c2195119823e10e288bd0fb1c993806700846ca22b12dc8775113895210ca888cd3b1b2e08546b5510f9ada34f40c78c768f7b129c20480e10f79443625b82c305be132c3bb87790f021f146dc872d1df619b417b860f0bb209ec32c510b83fe0a2475150838b1241e22bed0791f3e15f484142f585be0bd2884c5570725441e2be8ea08f7b3bdc2ef87bca20b0b1c0984f8d8e5a0bea097c4a5025d3e260c98f8c9a2700c46894b2185822c822e9c2d50ba500ee01d8f88a20700c469d4e2585fe3892880c2e313dd43fe16090fe93f70b7c16e82db13f5173e25785ce85970b2c09950e5820e38a281cc0ef0bf240e47704b2185964392575cb2115e611945754b2188d211ac59048c391862284232889c9dc30a3c77048c388d211ac46150ff8ede04ca07ec0e501f943f62888338a1f7005c00680aaa1f3150427750f7832606146a841ad835a15b287ac4b70f2543ce2468483086d43c686587cca1df0c6426550ed896e3bea875cab108d62b12874c05d0f61439e25b82df0f25259e24d849912cd439616789b281d3104407450e3893a1eba870c2c10265437e16182cca1bb3acc1ea40fd882a03f2368c6d101ed36be6d78f4ca1b710041ff8adea183100486050d98a0a142411f50d7814a2aea86ac2df204d2cde59b84651655080625683d081d3080407440fd840203f27a8c4d91ea12a961ff8aa49fd72ae47a689b09a8b36046c7836918dd34be28683309a4f03ac02a4d2580de3146022808c989b0114801422d845a3faa625cc5118be31340c381931895317e62881950316312a626cc4d031a3492628cc5118be060c0c78c4a98bf35140c28c5e98a334bc693818918a1434e09b81269f3b3e7456450d18206116a867c2bf0586202a866c40115c1432e39084caa193138c26c8602a18f1764813c2c3204e075a862cac108d62ab2861c2db04ad283620083ff141943061ff89529dd30b847744b078936126424b8b069f3b1194560449f893e0bea275c4b30891139627584e50c89006600c800d01e517962f28f9ca17f3d346f09016a0f312ac83c46478c8e04f26fec0e120a6417a323c0d5057107b60f6864684d337f449e893304fa252a06ac26901a9099e1338cde8e4f0b6c3935077801e41da2e8cdd90ba2124a85ec283159d3d8675a85131ec1174e2c885ef0ced035606a82098ba60822848c4bd0176424276ec2c71db942ee0a9894a9dbb128476e50b9895610ca85bc5f91d4542d62ec8674a1670b7c7844ceb830e31c20afced502be18346758ed107cd087e0fc821ea1630af415f8996a15b188c85650af8c4618b477f50ad8c5a3d2a660c53d1981) (ReplayFast.packedGroup 6 0x48c5cf8e8d0e6e37dc08e8bb30886396a000cc250286147c35b800117e6002420b8bb9023a000461281430a3e1adc5f98009082e2ee45f0818b179e09b42e28dc11866058c61b400982861cfc3a1861d0f223a345d2812317c2062c5e785c51b8230cc7d88c36800300240008369085e050c28f8c25082e1cfc30e812306b510be61281430a3e105c3a18791091e0cec24580f508b6199c1588665056a09bc3248537085e062c5ef8fb118d910be5e1841f1cf90da600486b706d204645d5818b17590da628f8c25028611b408e81231cc22e42000c0090d6e30940a1842f0002107c5fa8baf023a1eb2000c009085e30942e383690eda0004236c11d175d0006220814308da1d9c3b2861d197611840008e068edb04745dd436989160cec2478459090a10cc32c8369163e062c2208bd088db050c236442f984a1adc28f81431bfe105a004cc250d6e147c0a18d850012105c3a0876d16c6107c2118bf5172e172c217824904a237ec5ea84d919bd2d8e0a18e7c8013309435b8d8502862d8c08e8bbb175e107c22080090b492d8e35b8d8516c50da6245833b091e11645f2836917a92d8e2e38c250cb2122c19d848f08b2121421985c51b8231240b18c3906d22fc20b1c6b7008a050c15582b51f620fa42b0878d0f2e2dfc08a824102c6057426c81b1038a05f42ba8b63076e2e125bfc2b1056a09cc5bf81e71fe1361628f8c25028614fc1368d85082e37040be8bb707d22dfa6c2c51f028637fa6bbc1c5016135d66e586690cce19943ef895f09de14fc29b8bc317e2168c76447d98922122c242848f0b8a1f626b9c6670cca14fc13186409a3334642a54d6592ba25542ef892c9abf048c5ce47d9983a39fc3ec4d4d84e2062449c47ad97862f5403387ac9a7317145ab4d1f823a2d8268ccb61031a2f4a1adcc3d17f20d6c5d44cdf809e3aa266dcbdd032a2d5a665c5c5184d31960c68bce9893123c242843309160cec22c8c3317de30741b48da696a3062466549438cce198c75e90310c051f661db808e8f3f2fe46128e0d18790da620f8441163d050e1aa814316a20da434c879e8b83124424283d3039a0f421b4c3692026124424287d91d060f4c2e083d88fb31244242858d0b8e0f5a1b4c36916a2050c5aa8bff06ce1f621b4cb51028631241b48942989331945a74c23927e1a625e3c5c717fd2d465a8806b00d2122c158813c96a3011427ac3550119050e1aa84f51a4a050a49fc491090a3dfc65e83d689eb13d42a4ccf9185d13d6624835506f60df427a8549032a063449f8981178524fe184833b0cd2124424584850292014c74185151d0e1b9c34c8eb3036233bc660820b0a720eac20c8bc717822f445e68eb51c3e2f3c3cd85cb1ef915265f586e70a72307c37385190a921a641d58e8303621e343cb8e1f127e3dfc608493f9f0230722a2c5c517dd13d6624830906760d543348491091612140a484f10a8a13cc6778cc1178e2fac15882b51d0e3acc27a82330bf209c45ec8c2309ab093c49f4143989233e41aa8b55169a3a0c34c814309e616345ab414399f22d5466f814309aa31245a686e7029214546778b4906aa3acc20c85191d0e082c67c8b551a321e6c3cb87a90f1a15240c585e1169608cc5ad4143829231245a6851519de2d240a186e70a722d642458309090a19a42488cc116ba1464743820b06aa014c67c8b5519b62d447c08d1916ae1e6c269856104b61c742e58b5b1d6a2d2c0c5824f05093466373853916b21a641d58e8303623e0470f8b56989331241ba835506e234945a94c4999f231245aa83551a4933e60a4850918f933de0198e5c99df19a4333830921f133b624d910c99d3199c332904686b70d6c7274cdf96a2336e1bb8b5289eb13cc27a8c33182a3e046024b8987d2434c5c44cc38cce199431f8641087e09246534a8395062ab2653ccc3198931f63348667061241ea025c04b038a336a63dc6690922122c2428bf517d20c2466047b19796369c60e805d06fa1ec2636c5c517b900b601684f31e9d0c6e1db831a978f2f1c5e18bc51f022f2a632c36516a531461ba8ce898930dcc60d4bfd89e615224a1c37d17f91f6660d836916a51f5e5fc835d16c11e7e3cf8b5317fa0d745f5479f8f3e2d341b38be88f3f0d641b98b4e8efb04645d9473b97ae019c5e04717978e019c5fd47158a6e16d2373c6690cce0524183851509dd1b3627d841f07620c5a35bc4f709ea2fca30fc06d18a1149e27b835b19d9114e20f84ff0bc110be22085290c3d10b6290854c879308c430643c38a42250a1c1c7250e560dbe6ef8db90e421aa46e7416d84663a52005c00b02da31b207cc6b71d49014612688268007000c07c8051008e193c2e3835520aa0d5e1ab836f1b120d8c6c9436f86ce0de46c2435798ee31cc1af8c6c81f3000c006853106aa171c68d8037806e36146bc836b1b1102be21189308007000c05785c701f105b66bc83731b1103e607c8c6518ee0dac63940f981f20de41b98d7a81f335f41b78d92815f192c2ac8095000602bc1aa8337066a12a407c8c771b4236243cf84571aaa348c0c4824d0b8605b41f98e01197a34f4018869481f30d5400180af01f20de40b6c559066e0cd425480950c9e192c2e385c31b0a365c70084570f3e32f40b68d53220634ec0c4869481f3156419b83350952))) (q (q (ReplayFast.packedGroup 6 0x2fcc5c6803900ea38445bc43e18c3a17643cf423182c613cc0a1854682db0f3c28d816309e600040a18be9169e0f8472f814300722db40e2816d0c1a30141188e4f17310f86019851b09e6050c5eb819519a61e3430e80391f062db41d58d76879f00040168c0a8713122c2478f6e862733bc5c941638002058c2e28c0082c733e466583090cd2199c0a481630a7213bc2878c3482c717145f78c310a3600b45ab803302c62fbc0a18c1d062630cc75e8e4917410c4e2308df51969058e2e2802d16ae00cc0a186690cce052466d818d1796150471580811ec209241318bb51866369c60e84451cdd00b61c48d24800300b40008c18805b0c4c2de83cf062600b400085c1067619a433283e9185e0f84236804b16ce06340b18b4088db2e040c6818b168604945c143cf985e1994334831307d22fe41f08cb30c3a1e341e743e983d214ec2da43cf97f213dc28f80010676050c5c781631a310e562e0817886270f7c61d41798cd2198c28781c70b2d058e02280691ef100b65fc80010b82050c3348667029200b40bc850902c60ec41ca895282c705e4284816301b600040a18149062640c433386630c06182c325820b181a305c21080048627036c3348667090a123c21d8c15079e10943f483e882f300b427e8163007a00040a18c2f0a3e152c679878d0842187472e8c0c805b000460c816301b6000419d81430cd2199c0a490310626144c016846d09a210844aa87e902f1134633486671836154c2ae87df09dd11b6248848b090a123c28f8e490f72073660e81cd011d0c4e0b180db2062000419d81430626150c1c9895508421094610431382c6036c81880010b820cec0a18313085e10944aa87e9072611b43348667029207342878b7507d315542774313876625842128c3307d216dc6154163890a123c0b18ebd08660c4a217cc33039a2de21cac7e307290f3e4aa841f18190c4e189816300023af460a833b0286303420f895512de0c6e2ae8392807300e418d431382c60f3c1d883b3085e0c4a236c5091cfe2dda217c04f0a1239fc7888b7686270ecc1d88143085e25541898315023e11b45ba8e710a4d11b60e68c270d762d5a217c00106760e4a1f4c3df186d0f3e00085c10fc6050c4a9833b0cd2199c0a483930a120e56277855712c9058e00085c10676050c5cd835b12a640c40b18961173a0e5420f869b17490d6e1d883b3050b2e840e68b6482c72e745ca80010676050c1558663056a052481881630a2614246df8ba5072635920b1c33b0cd2199c245848f02c611645d384410fd6255c4ba8179a21213ba0b1c16320620cec33486670916123c0bc845b04da2e4c1428cc5173e1d0c3c88ec2850b19a4333853109de330c3f4864b083e2e920bcc7eb12ae13bc298839282c710fc5cd86690cce19941ef8ba30a6e13bc31f87df001315747ff4001984a0004004851f02c63af40bc8e49175105e60b185130cce198c6128ebd2062182c11980090a3e000419d81430cd2122c2478149172e2f540bc845b175e01942218417079e1fac3a08bc309de343429f8e1d04a22fd20bcc1630a26309475e81490286171c0008b9702320cec1cb8b4d00be342c35a8cbb1aea38545fa41638012147c0008c250b8e0cec0a18667090a198c332848f029210cc35b816317e615343c5878f1976096c20b8baf02f2108c5cb8115072e2d346b28e151ebe082c1188bf5087e2f546ba828509b232c20bccbf3091e1214219814305560ad44aa8397022a2e5c08e817917a9058e612848f090a10cc004851f0002171c19d81431f1e058c1ad8955072e048c1f487850f16392465d8417023a2e421f4c51f174a1cbc3988cbb082e04745dc435b883e10845ad81231749058e0048001184a3e3c28f814302c6107c2108b5b174a045465a8bb90f1632ec20b4163891e121421980010b8e19744b74009800230942e3833b0286122c242848f17da058c2198c2b083e25541cb800906b6045422d8bb3088625aa1adcbdb18560aac15a8b9f02f3090410b893082c7171c5f68001184a0cec0a18ebd20622e7c210895502c60e5a000c5c7000230ba016c5131285000628f8001184a050c0168b4d031a2f0c2df85c517e22fbc7d8878b1976385420b8bf504da2eba016c1790a3e171c612833b00020e5c333866306b600b41b4c5131d7a08cc818860a805b1714612851f000200b46198f7316ad00b661280010a3e00b41b48c6516b50da67b98b60805b30942df8b6102860da461b8fb10f1a187401683e916f23ab45c643698a3e3dca1adcb4b0b8a336c1ad8f7317c10d6e0a18491090a144c75e8e7f20622e541ec835b16d105e628f85c7184a0cec000839702861244242819503162d345a48d390b8a05e42898ebd1cfe40c45a283d916820d6e21083b715b505e65a6827b06760e5c242848f08662d6c20f8e7d15d22d1c1368658800330942e38143008a00042898ebd0d3605840b1817909ee0d6c5ca818b172617146e081c517422e8c5b28fb100723ac20bcc1430b8e30940008ebd0d36058c28f8bd50a8a062c5e18dc117e23ec43c58cbb082e0fa45d78b8503ce05e21adc1430b8e30940008ebd02c6147c740416397da2e7c21081191766110c73e84d11c05001622080050b49000661285c7028600045f68c2b0efa13fc2218e03023e2e7a004c4ff0286) (ReplayFast.packedGroup 6 0x1745f28e150b4a1d143a184190d7a1e4475d83db010e0f1c5e08cdb0dbe3ec45ef405d80663af40008e8704662e5461286e7028614fc5e083db031a153a019c0010a2a1214247803319be10dc0254033800200cc025ceb30073100c75d403380023a1c15582b51d4500b6047803300021b9c016804b0a7e0a140bc80011d0e19940e6804b0072190c24784851ddd00e601680010dce012c29f862f0a7a017401c41cd80021b9c025862d02f2050c4ad832107ee2592025c02d02f2023c2a180010dce3a1c0a1848b091e1c640e6804b12ea256c1a284588097000401c803307e60c4c6118f7f070a012c6004317859e3bca189c02d011e00cc00086e70a760a167bf8bcb03162f720e6c313087e0a140e64313800200cc7bf8c1c850b00e40008231870a36da0e6c039039a110c220811917750736603844502322ec20bcc3f3000205b649f8eba811f00e4019800102da0e44047416d87e6308c00040af80020e14692408f9efe309a01cc039005b0fcc0168000807300e401980010a2a0c1c3348491091612140a48f7f18022d5c5ee8cf919de33043d88c26807300cc1f980010dce0cec6118f7f0072012e1ef8c30807314bc1cc402d927e00b475d403380660fcc00086e7184600e41c88cf90a5e2d3c1ef8b588073000474181f300720fcc49f8ebb18461b9c15882b5005a0e64025853f0e3e3fc2025c3f30002308c01c8399127e3aec0168e8705560ad402590b700bb122c1588665056a123c08c826f00b3116c321404b80020fcc49f8ebb005a00e465e8e87028612442458485091e1c6402583b516da2dd45b38b7b011e2da40c58e2080970fec588403980020fcc49f8ebb197a308c0198e870a2a0c1c3348491091612140a48cef19820e145a4802d16822d545a58719076a062c4b2403387e600043738515060e050c3348491091612140a4807f184632f449f85551d760e640168cef198203245ba8b6716f643a45b4402d800214540298485091e3dd2000c059006633e4000807f005a0fcc1cd89808067016467c8c2f0066000401683f30b82050c334866509e600e45e1818d1eae01743c581d11b9602bc1da8b6b1cfe012c26c8b851d5616d45f840af80b233e4000807f005a0fcc2e0814302d900e60a18001006600b467b861d0f1a3d5c5e94033862600b40198bef07662ddc00083f30b82031c0258b8a8067000403f805919f200b41f9839b00b233e4000802d07e617040a1895302f2309c0c6898117950006019800119f22d3c76581b117d2142401683f30b82050c0bc8e7f18022db427e83b100721cd42698e1f0b7a300a019c059005a0fcc2e08033015e07340bc8b56839b0c4c0e68b77005a0fcc2e08d76839b07341428313183a05243338669061230c429c84ef0a2630cc20f823109ee00b41f985c1076632cc30e878d00de050c2a3852107122f2a189c02d07e60e52142c3090cd2199c0a48bef17e2143c29c84ee839b00b41f985c1039a05e45f741cd8a3600b40a184f70a8e1e3430e8cb3039a1cbc189842f1d7a0a120e6c4910916121424781cc8627050c28d802d09ee151c3c6861d1c9e107c18b811f06b508c6242848f20623af421940af806600b41f985c102f2309a019c309005a050c3348667029200cc11880af17da30a429c84ef0a2630ac60d86cd0e6e185408c811f024a2ecc5cf8bdb042e38d2057c31317e205243338669061214e4277851317e6050c242848f17d610cc6e08bc3024a2f540c587a3175e04545ea82ab056a2e5c6df8217015d0c4e016806f07e617041588485056a123c0a483b1062615047158cef0a2610cc6578c37183e107c23c8b0506d23d9a1c4c14919de144c715854108f20da47228b0486d3122c24782611ed90c4e0a18313179a04640928bb70f462f7a189c02d076213cc5e981490cce19a4184853909de144c01683f30b821484189827b031619744b243138292199c33483090a7213bc289802d02860c4c72f8cb88627050c01e8e5f02860c5c189841f174a048c1f043139abe2f62118c033061200b40a186690cce05245aa8b59169a14e4277851316b608c472c878d0c3a1b345a9423196aa14845a4807b195d05b61cd8952806700b42cc856f07e61722016c02d183200040198bc682c72f5c15882b50a6214d46038d4d178900ce2a4802d97f230640198001181600b45b04033806601660008c0a806700cc60c805906d216fc61b816d179a14840b1416d9c56098c61c851d02c73dcc60f405d831a01741e14059806630642df8bdf032a0c2460f81430cd2199c0a480590a263af42778ba30a3238f202ccc1f186e39947d74033983208c40b683cf0a36058c5b083890c3a0f240b184f30002050c0a483e1032a152c3c587911b9609dc0198bf30a2633bc63d8b51178500ce2798143006600e47c180591842144c3ec4059828600cc7c183ab032a1cbc7a98c5100b20c4c5bc804b17190c4e0a485131d7a0c4a1f0cbd517b22f843978ebd17290f2660c8163079e2d841c4814307c10e2628d84f30286398a118c16d079e146c0b184f3028608c43c6878b0c3a372c1b4838907d22d345ad80391c9e2d041e48b4487d30da430e816309e6050c1f48eab17862f3c01c8e4f16ce2e4c1e4c1c507910fa60b1861d06d2050c1f084f3179e0fa40e88e3686d3199c331836887d3)) (q (ReplayFast.packedGroup 6 0x3e8c3a9831c8a03007400a44fd888e30fa27bc7631f450c76160831c89eb12dc1e144e58f7e06140c98d5889a306540c88c52892b234423288e288db12dc25988ec88a731cc0c28d5282e70b942d180bb02e510ae05288be883f0b8c1a943db9e4635fa0b1c313121d012e161876880470b6c4d3401d8856058c025801d00462dcc0608fc1083e073418988a90712114c16088c3093a228444e889b09660fd426387791bbe04cc82f83db1f9620b2230c2dd05f1114e7ca871288573e7c215810302021392221c2f11e410c2605d90e28097012c184442f9bbe3cd2215c01d0046106e26182f116e6423a1d8c0011d110c361748fc88613199481540af86120c34057439185aa162c33b428585aa3b9200ac01511e5014e25683b0802b00541424027a0be1d74215401587220b1c029820b002a009c0988ddf0e4a221420d842f05061fba217c2f31109107e2ae8f5c88370b7416f881d16e624021fec3d90b8a0f4a1f4c7251f4d009e183830d094a128445a86b1119500560138015060e0c3407985f12171014e0e683e900a623e21f4c0db07c2232c070828487c30c1c18684ab08690f6e44d80a90ffd0f3e2df80b287931de46dc8ef68637132418d84ca878f0a0477e431b91860c2418383f306350f0e1ff84ca876f223c1db88d7120a0a3c482846511d2058c48782df096e198418490e510c61fc41408497060e0b0477e87230e4a1f146ef86891b52106c21086f707ca356a1dbc307120a0a4e2fc8fa88287183c876404b910a07344348309002a0c1c01188890aba0e5c1c9804b07e621bc056839f014a0a4c2558143111d0a4e23f8885096a1254184830d10ee0edc2328292876f0c1c2638b71194a1ddc08f8c890ded0ec618583071e3d0e56189890485270a4c43e43858626223a0e6c38503990e4618988f8871f12fc24943898be20c1c18690b882c712fc0b1431380a60c4c1c2c015003a13d2189c053039b0c24183800a82f30e1480d40538286014c4658ded050905b620e86f680a705b40a180530612009c00e8015060e008c25488b111e6406c2ae86dd072e1f0c6e785d9223105b6183830d02f1058e184830d1ed5050e18984a705fa050c0b18053060e1de46ef8db91f2e3dc404e856f08060f520a1c14302da1de46ef8db91f2e0edc7b8416d8626129c17e41638626129c0b688b9099612c40b1416d82860c1c3bc816d071d058e184830d099612cc25b88af1ed622fa0a1c313059e129c013801d002a0c1c0118163028607343bc82fd11620e7c7c98385814a3b6a0a1c16302860c4c16784a7119622ac25a84cb06d33f7c3bc416386d2100c029414386d2014c201841902860c4c253866b060e12bc0b184b509961de46ef8db91b7a373c2118beb1bb1050e18984a708fe12c40b184cb0ef2377c6dc8dbd1b9e0e142118142870b0c2c18384b10626129c23f816309961de46dc8f710ade377c7cb809d07b2073405288aa82c70c1c18682851bda232c0b183fc86d30da4004805286d30c4c25388f306d20c4c4798385013a02941c4438f839a22aa1c4c4a7060e22e41c483d4870b0e1418988f3094e0da67cb8ddf06d10e160528384871315bc7b887c10e420bf21c2c053080622e21b4c77905f90c4e189805286b712d4264431d85be0bda189c3f3060e0c241c9855d07f623ca142c091108107366ef8db91fce36f2057c4c121a1014e45183fb1146129c1848053099a132c05784b10966227445081031dd9014e18387791bbe36e40298dbd1b9e036c2ec8439113a05b40a1417982c610ca0b6cddf1b7236f42128dce82c7405421a4143860e35f2057c4190936014c4618779099612c40818f48811f02743ce406b883e10841ee40539b72377c1838dcf1b7a176406d842308722272025c4031ffd00e6212831e8067140401f86e108a500be02d80311ea900b601f831c800b14f43bf400180020014016841902d900b6002802d181a00043738143005e303c67c85310a6a00ca017c005005a303400086e7028600bc60985390a7614dc019cbfb0e2e169460b402f805a00140008e830362050c65e8f7f16de30442798fb10f1a1e5c0528e1e800b0004035838100d6014c025802f184a0004743803304663af401686e7028600e410582ab0cc6199415a84190bf20c84002897712fe25f44b384b709963bac3bc4005832a062c5a28b4f1692001429f8b5c80d7014c025802f0066000474381431d6617e47db895a80a70004029848b05620e3c626808d00bf01ac09e404b984a000474380530286122c242848f00960e3c057808d1d663bbc0358eed15e2302c02ec4431779012e01780011d0e00cc119820b0dce145418381430cd2124424584850292012c02e8cf919de33045aa8bc90f4a30b202ecb4f17fe0e340b1404b8002012c61280011d0e00cc1198ebd0dce082c0a184190bf201741c68b9f000a30b429b8b891851017601780010dce050c4ad8c2f0a6a3c6a017cc2500023a1c01982330dce050c02e8b4b005e2f6c67c85310a6a0e340b18be50e763acc20c85a480bb30940008e87006608cc373851900a6050c1c78d25011a3acc5eb806b083239f45d6402f80023a1c01982330a2a050c0a48b4b005e2f5c677838117823acc0c685f912b500be0198ebd00023a1c1198b95169600bc6128515060e050c334866700be) (ReplayFast.packedGroup 6 0x122c247806b185e13e40308f5b0f16372c03d8bbd08ba34743e38bd280f7015c0358061005601c45b0807701022f4a03bc001177e30fc61784f91eb600c43c882771c3501c608e802a80c3015c61f806b185e1474015848b091e0df41bb8b61183201bc6ea8f59048e0d4461d8c35171e11745fe82610f162f4c6e581d500c205ba035c6690cce141c6648d1a80af00ac13d86670cca14f422b8bbd00ae30bc04a8d7300d218fc5e9843f00c601ac7098249184a00ac0008bbf17f2140c7128121175101ae02b8c2f184a14f472186690cce01bc6648b610a0e0dcc5fc40578a7a015c7208b6080af309422b8bbd00022efc018837d0326016c04382770f2213e4216803393022f4a015c001177e2f9c0158b61031e015c0358033185e13e403880771816115c6128bbd06fa016c0178f8704ee2f4c3c88cd70a9a146c0f48c3a80ef00047c48bbe80e300045df8033185e00ac5b0807113023e246054071806630fc0388655185e2f9c0008bbf00562d840c78bd316a20dac37483751a022fe465b807388622ea2038c033185e01ac0158b6100022efc7c48c0b1c562f9c0008bbf16c2063c26a8bd280672f9c0008bbf00562d840c782ab056a30940388c3f00e630f411f8657042a172c52788430f4a00cc1b38bd317f2302c2838cee80e700240388c3f00562d845f38c2500022efc0c780310cd2199c282807309de31f429a8c0b0e7a2f4a039c071187e00ac5b08be7184a01ac0008bbf02962f4c12787a5109a084c1b98ba908622fe2038c00900d62f9c0008bbf0cd2199c15582b50a6201a42ac864b000613bc61e823f042a20aa035c02b16c201cc6178071029601ac6058cef00022efc5f38031031e092434a8c3d0a222fe41ba87c7087e0ac43318665056a041c5de8273005e18c435c8c2515fe2bf412d8df7050e11bc24d90d480e701c40a5806b181633bc5f38001177e00ac5b0818f006214142838c3d17f23a9437186b31f5e3092035c00900e2052c334866700e630bc29a806b09dd01ce0008bbf00563e245b0407184922f9c0008bbf00562d840c782b1056a2f4c138826f08ae01ca02bcbe700022efc0158b61031e0ac415a8057049201c45e9826f00f201ce6058e0b022a1bb2038c48b056201cc81b406b97ce00045df802b16c2063c15582b50a0a141c86c8c3d0fae0854496405797ce00045df802b16c2063c245848f00ae01ec03b8c0b177a01ac61f846304a2111c49d406b80f6302c5b08001177e19a433386650a7e332432085591f1230ba02bc00900ae006c5f386690922122c2428bd300d630fc0388c0b00f233a46608bbd184a156432e8511049a30bc7298bf880e301ac61f8bd317ce00045df802b16c2063c33486650a5a0bf43768ec91d2e07445de8071171e075438a8c3a85fb2f9c0008bbf00562d8408ac2771a263092035cbd300ae2f9c0008bbf00562d840c7852b0dda1d0c0358079022a302a035cbe700022efc0158b61031e2f4c02b852b0dda1d0c08a806b181504565b08e15184901ae24582b100ea04f2034c6670cca3eaa02fc009029619a4333836506b230bc5fc85350a0e13ba021c5370cce19946f58649087e0d0c1b28003185d00ae24582b1005601a402f402b85fa04545f38001177e0adc33382ab0cc60ad4726808d16fa3a14015804317f22ea411e85031d32084c05186e3126e029448886b3125e0c7c0e780390b261064035860b1b410bf608a8be700022efc15b84910556121415a81231fa2060c5d4823d17a6084c2d8806d0b862df47428c35039e0f6488e8bf8822b2f9c000830706263f446178115187e14741c24115801230643348667022a2f4c0a585b11b8214fc2778b7d05fa30ec286851b06da2fe208ac001177e13e4290854d0f1a1e2c6808dcb196e388c5d4811517790e160008bbf09f215343c68d01196e047c5d4431380120c1c5f38001177e19a433382ab090a198c15a848f06262f4c0c187dd06d630fc29884ef0a0a43642838c3d086635921b5c2b1056a183c1388938862716c42e182fc860f30641838bf906d63092183cc19060e011c612835f1cee302a183cc2f06ee3092091c001177e048c5f3818f03062d845e980431c95048e0008bbf02462d840c98185185e2f4c22a8b8f0b8e031c60c42fd986a30640008bbf056e1244155848507ae2df40e783b5036a26da0e6c3fb05f906e68208132815f0acc154823c80a7054c0dc401d893a0b043b44015857a3bd2004c015003a14040578385015e198c00e84ab1bb212c402982c1093a002416f8768815f014c1898009003a1404183890f072a1424149884705061fc2004c00906260f8405788e88013007428081cd00a60c4c1c484b3093a0f841ca88a9076e211c3f88283063a002439583f321950f86029801d0a020c4c1c482df05820f8406d91228713243c1c2c38912110c6e160849d06170fec3c9401d80a6005424e8501015e11b400e82df0616125418d87810e5a4272185c501015e007400a849d00a63e8c3c0872d05be427200ec015093a23b446d8465002a00743b18fa0803b005402982c1003a04ca0b1c2e902020a2474f40538a02225c1c28015093a12dc02984cb0eee1de43e28ddf1e6a1ff40cc81f3102d014e1f983ff00a621ba025c2df096e126c025401d813a0c2c183801d02c61e642154509893a))))) (q (q (q (ReplayFast.packedGroup 6 0x10e402f8eec827f10b4160814b085e04fc469884520be377c3928779224223941c482f704f609f4183885e827f04fc4198431104e0b6c160816b05ee12d41c1416b8862209c14087d4827f05246f687d10cbe1274160814b027e10c442882db04fa3bf40fc831721fe36c439187250142027c38d8ddf1b721f942b28da91ba603740b58d288863052c0a7828d1f3505ae0b4816b1fed10be47a883d1bda231a1c4c2df05b6242c1c4885e885b240c4218ded119910ae21286c10265109605180a5100110860a781491c65105e204802687c30f842ec885d04850f8625390d4876f09f41dac2c31bba19b21cac4650ed10e2e24d81d687130ba40a5814f02223dea1c3c4ad21190e1633282f11bcd0dce17d836d885e1c921b5c72b0e420732109c4031fdd01460a581491a76325c64d8c8d190e084c028435984fa0bea1a8c01b00422dcc060434d83f237c21a1c013004202ac7ca8c5c863f09fc141884a8627417c4394307820e10f217ec4bf21490ad6313862100e241e2158c57705621a4c23f848908e20aa42b642b1854a0abc23882ab890615b2041c1150105087e13e821e850f16bc1a640ad8bfe3a4200bc017001a02b213bc2930d323b82138c4b907f20cf41f7426f8356441a132c46908021332131cf29019d07a625981e884c318dc319806084b70b0c81442238582088c18e42539bbe36e483942518d8a0342126cddf1b7236f46eb866c804f128407080268113022c0448028849319e423f86911bce042a11fc4e1051607fc27184d9010d08f68048f24842b159c29c806083fb3e1483c82a7054a0e1c34785ab00e107a624b84c883ab0ad433182ab000208f43054009801215f20c9c0090bc90426004810882e3002431e416f801242b20a0c009215d04ae004904c824700240fe411d8012399a08bc0091a29045600487888217002470b409580123bfa043c0091f79020600485ac80f700247da40778012042a039c0090da901c60048f3e80d700247a5406980123cf2033c0091999019600485e880c300242774029801200a202cc05b01a61b4402c405f80de343a02ec4f90ebe32da024c04919cd01660188e1880af09f477e4043891619942478ce900b100fe5808a531bda2bb201dc5351bf500ce3e28198805b129c87f402b80022efc0158033181600ec617802d02462ea401f8bf90a0630941ac8e8d0e6232ec0218bd300ce3314703843f00c2019461f4043805600cc605803b185e00b46128123175200045df803f17f2140c1ac8e8d0e6232ec02b8b610842123c24284351c12010c71f8bbd09fa2b9202bc27b00022efc0c28e1517a630fc04a8d72807f00240198c0b007630bc016802b0a0e157c61f852902462ea40008bbf0cd2199c245848f184a11642208057007e227c3a084ef1a1a14d45e9818500ce2d8408e8bbd04a6387202bcc25007630bc0198c0b06be015a016c03b185e00cc605802b0916123c016805d0c9e018422c8c2500be0d9c68f405d807630bc019802b0916123c02e806919a2019202ec0330916123c22c805c80bf2ef461f82b1056a017c5e9827904a624ea02ec975007630bc0198c0b087e0174032c6670cca14c431f402d807630bc0198c0b005600b44ad80618c9e017661f84411849015e2e38c18805b00ec6178033181600ac4ab802d1876149401f87450dde010c5e9806702de19942d1895e8087122c2478e0908b500fe662834317a601947048bbc805b00244ab803b185e00cc605802b00022efc33486670916198c247852f0fba257468b84ef187a13c42838bf9005a1cfc6628bd31c12118c2ac8d72805b00fc30e8d01005a177c0a0403b8066302c245848f184a0d9401d8c3f08b211044ab8543007600cc6058c25187e11041b2848f0916116457886530bb2010c61d866515ea1a043318af300022efc091818703262ea45e98b610b622df40959027155100ee0158001177e00ec0c3819317a638fc5b0403b8066302c61283650056199401d8d7317a6015c321824904ca017465340578066302c61283650a3e10fc02b8cc480770d9428f8001177e13e4326854d187a1e343c58d01197600ec20b8ba9022e2ef2021c033181630941b2851f005600045df866709161994247804317a614ec03087b304c638fc326864916c230f421f81931ebe37343c240618012199c3348033181630940218bd30dbe14ec0a583650a86122c2478c3f08b2110457886530bca14445728bf908422ea4091895680870d940008bbf09f2061c0338043187e3d6c6e68e068087019c0008bbf030e0d9428f84f9085a05c43c582491976010a02bc001177e1d0c3c88e72806700045df805700c230bc0c3803280c3015c0918ba9005600045df82ab090a0ad424785331a2e30f4122821900c22fe421d8425106631f42ac8a5e80c300245d48001177e30f410c82b5055609143348667090a123c28384ef184a10dc211883280af309402b8c3f09160ac415a848f00c22fe40358bbd08ba11143e38bd304f2094c53f837106e630bc1c58b6080d7018402b8c3f00d63a9c617406b97f200ac28e8e49022e2ea2030c05700c215042998c2f00d601c41be811916c101c602b80610a8214cc0358bd300ee01c45b0406b987e30bc5e9848b05620ad42478bbd08ba09e4222825315321bac039865280c3015c61f8001177e) (q (ReplayFast.packedGroup 6 0x395221ac07300520cb421a44fd8bc60202026c04d1a9513e67ee875489e714f412344f18c1e1122277c8391e0a2382276c3291e85139e0ff8fda87bb07fc1448f12811f0c841ee85d91fa6446c2b7808f0d4913963a683bc89bf1764337856f1fa5135e307801289ab3d3440144c5874a01ca218c4c11dd9017e29e805e852f02ec16e83fb096a10c43c981cd052e3c343bb44bfa09236b2258c091093a248c1c2895088eb048c09e44739ae231e40c48d58887743345894173870a11d40b9443386da10863b1814e87bb12a41ee8dcf01b61f047818de887b71574201839a8713299459185df16750e1617283fb0b460d4a1bac2dd0f250db624c84f486d70afc8734351894a1eba18fc0911499004e009847283fb004c0fe431b802610ea15ac0130569020e00980828113004c044421580260852130c01304c108fe009823e800b004c002400980260022189c0130ba1064e00981928213004c0844171802605c20b7c01302dd050600981408257004c09541238026048a08bc013022d045600981148217004c085409580260252043c013010d0206009808080f7004c03d4077802601da039c01300e501c6009807080d7004c0354069802601a214ec0130efd0196009806480c3004c0304029802600a2133c0ef030b0754246905682ab0af4873414b9afe0f6c6ca837518e505260c18d58815735c46a481871a6901466aa8d3d030a31da012c4e50f7e34a40c68d40802705240558025002607cc253805121be0b7c3958db10e42128c402405180a223f20a4c881002607cc14e40ab96e6004a012c01316e60094485802511ea004c012888b05be07cc405801b86da405a009c0130296006c40a87db0156212c0b4835101763362055c3890037004c055802505820e1416881c90036208447a813f85ba1274010c36b05f1006e09f81490036206c2fd87251bbe36e41a88457063e331a00dc2c10036008406084b11f820f2c65f811b02aa099a009c0250026224c411890b0bf61cac39084a311f9004e055831b102a00944458013059e129c4358f931bbe1de427a88808027009444582cf0fb6139c009801b029216340cc87c91bbe36e47cb8dbd1b9e027406d85d9084220a41898457095240f4129808d10ce346c43c8085067a313a18dc025086612fc47a84b7063512fe86f87251b72377c39187c50586009405584330cc206c47848f971b7a373c7b8809f01b6176427d8421027e084438d85650aea1e540cc86f4806717ec01987228157004c00d8021097e1fec40a80ab0146030405d8c80897f009426a84c5093a12fc6d9880a89ab131401284bf10411316012881b100a024467088fd05ae0e1225fc49b004a433c25a83fb0f260b7479887f48963126c25a83fb0f260b7440f44a38936073224ac49b098a3bda151c1f90545013e741804f08710ec67c98f35138903e6256867c80db01b40228513076100be017818f01f1123e6e58e2280bb064402e448589a61e9a139c625040e09ca239c4ab0be241e42c185770cf2194c1538553199e0182237c55920c511b62548fcf2145116625f8629050d041e25f8106856b33d4146862b0b4e16ac0c9865683fb0ad42f881fc86130af422c412b851604aa177c3850d390abe170903284270fec18441d58952084a01ec66703a900e601e8038850313cc70f415585020552083c107213d0a1e1778286823b0abc08e44638b023fa20b8c66302e1021e173808688b309f48324457858e374a095c2e702550a560a48f60841b0a5410643eb89720faa22ac2e50ae508b6000822c887b09ec62f42b7851a424a08ec2b7023910ee25f82610d2110c616e847308ea0fb43838755052e3f72215c4b50f25106e24e83df8582439a1a1c0e122450c7e05d881a839f09f4404414d8582448a012c02505aa05340a4858b0686073a012c013004202ac18f8025095a0f7c04885890cea106c84188ee884b048421a441b8bb220f426f84ed118e182410f843110b10f7e1fd831f1e620b0424e801b0042439c40783851f3e0b4c30787f7083603d408087270ff10e8625b82df06350dce160830a863f220414ecf310ff50146798880e804b0094028866303ea0bb45b98de705a60a743fb87d310021fec407828305be077214ec425053a1f84435882f05060dca14ec1f505da052c0a6849907fe0a7418f85bf03e202d43d7431f8296052462283a11a750a763ed843b05be1fca012c013003600940108091100a22c441e80a711021fb47a686d90dfa0b140a98283036e0a74404414f858e3e4a028c12500fe047c21e842500a21fb43f087d5093a0b1c1ff842a80a3049408f843d0232052c009814f029207d46718281192a323c0c38c9d0b8e39dc2de805119320f7c64f4281863e20a41408826887b053c0a48e2e88771fb43ed87d30fc21fcc15f849921e910ce16f82dd104510be391909c885b126c12d43e78bba176c26b43898862221a18bc2cf060f0a0417b416b851a0c1a09fc13f107a21144218431093a0b0441382db062e09ec81382f922461764392872b01b6377c6dc87211f2e05ac1c48836862f0b6c24e82c11ba23bf418b90ff0bb21c94395856f013a377c3908da901b610b441784a907ce0c84129882b04ca20da216c2db03b90e2624e84b31f4211a4265882b09463f0c417416ba0e611fc2738103024e) (ReplayFast.packedGroup 6 0x17643928b2f16162c742b78ddf022e3e5c6de846d86560274236436985be0da22a3c54509aa0b7c16e82db145627cc65f8a2887cf0f9c70f44d585860be42a3872a890b121426a45499e6226b2299c49b0a750f0e29983c28a8f1c8425145458a8a2b1c5b98f3b07f607cc79789ac86db14cc1b6454595922b1c501849b070a2b340598599197e0c0c53a81691291137e2658d511a861dec0ca8f008343068426f4541832a3c9a29dc1cd0a671de46ef901a8a4f029405189be8a3f12f46e4451d8aea0f9e26984de801300241f3445180121142280c0090d3d13be004869689bf002438e44d580121daa250c0091b89121600486a6889b121c3da44498ab20cda211c3930a7a3fca1ded0e7145612d41ba436985ba28aa1a1c2dd033e3ecc7d343278ef21e048278f8c860b07e47744303894602ec3bb870103b50c063e58ee885ff0fec0b9429f9c3e12142f0424989be19b20f4d0990ef1073e24e879282bb0b3c87340c98bb21ed202bc15d1daa013a013c3251e6d0026004802705e2073c18083030191002602b8009039e147c4708469114a092445b832103d109ae29e826a83d3009c17f830101663e7c6bc85ab04d505e6209806080af009c17881cf093a0c04181805709921ddc0bc844910f6032665680b5019105e602b8178804f14ec004c527039e12741828303001212d401381e9121a197c37b877707860c9c45e41e9804e0024293908320f2128445e4027839e002429384b511b207a4013890c83d3073c24e83050606197c28086f71cda1edc2118dce804f0024293889511b2073c1608027055a0ef41a1884882f30b040e7849d060a0c0c14f8e6c8013110c00440c987f61aaa004c009039e32fc7cf860f02f2032443a81e910f505e60e7885303d22152064c2c102f23e7c30780090192073c77e827d06d207a441a80a911a907a623281e886d305e447380a9107105e665f80090192073c1678179096621ec816885482f30b3c32f81cf093a0c141818e6d0dee147436987770f6e373c354885305b60c5c3f34057896a073a004c1790492002444682c10192130c787902d10c100260648f85197e00243b982bb109e21b402b88308493073c25a81cf093a0c1418182490dee0a641b481cf093a0f0a124c1cf093a1ddc1e1417985fa11340bc8248889b073c25a8327859e197c0e7849d060a0c0c37b85010da61ddc3db80db1f2e132c6e7866f013a0fcc2ec856f0b39092632f81cf093a0c1418188ad096639b437b850108d21edc06d88991b9e176421c8327022d032639587210e4a377c39187a1039e127417f830506020c0c29985410a8a02cc7cf84430c1e09242598fa1089a1bdc265851d01ea30245fb90e101920f2c7b28b5e8493110c05982f10cca073c460887b20be36a441c84ef01b60a3c2f98f9905a612b412185670492056c26a4545839e2354890844311cd150639181cf093a0c1418185448a671c946ef8723039e1274182830305fa14cc2a085458cbe12d437b45418e561c843928ddf039e127444688e7058243846d484b304ca027406d84cb114e0fcc8348f93117505e60e7849d07fe05e214fc29f0ed10cc616a8f95066234bc28886768a77149c48345338be212ac0e7849d1f0a41e415282bb0262036c21c84370a1a121c34886930ace042a297c5d903f5149e0e7849d060a0c0c7a285198ef20732250c1cf093a0bfc181856f0b16128228ac4ab00ca19d226ac4d5115909ae23c826b00ea0f2a272c62b1e1e121c1038d0519ea16ac2d3807120fa0182103c2071ec50ef616d82dd053e0ef416d82dd197e2dcc40943bd839e127417f83050606209443283bd11d6009c25984ab20f2420c37b82850ade22f43a4852710210ef682480bf056e43942ae86e4855b40047cc85f3051e01c431686568153198c7828f9905a617cc240847f0b0615dc124810b055a175c34685ab00e1009e0e7830511b223ac23283bd102202a445e84ad0b123c140138674877b0c141c88fcb004f176401388488153073c24e82ff060602a47a686d90dae1d343ad83bd0a3215bc0708f991091128640880a909423d3213bc28f05263b842fc85150cae411408582770b4e118c74144a189ca1b62225c0130b0615dc217c62d0c4601820e7c8f10a5e22cc0e784a1094e232484188f6839f220c22581cf11fe0c0c1828661085d14be441844b06060c140e788ff0cc21294217c6f705be10ba293c0a90779140618283030a01112e0e784bd11fd073e441852711ee23c465f8f9f10b6188431382db089622cc08b80710ba63e6440381cf107d112e29388f711e232fc42d80b31f3e112c46484ad0b1e3c14085883f0ace42d410f444b8a4e23dc0fe88f0889312e4182830106061b243d0844b01ea0f2c22480b50c1e3f541f8452d8bfa169c13042b18b4e0ac2295c5910cf914a620684c308b90a1e31d828685fb040c17e452785e2130c34886930c1e166429388df0c5223c2293c4a70cbe0c14180830309721be429386ad01ea40441f84527894e197c182830106061d82292c4bb1b9101de260807702790f6e19083da8a430f2c21880750132048c060451f91c21194467451d90f6119443a451985fe0c1424b84288a270bc4656450f851a07ea284c5d91bc907a6182830109d61eac0f4417985fe0c0c0bc450587460182280cdbd094e))) (q (q (ReplayFast.packedGroup 6 0xf7c83b8481091a19f46a5820101e5013602680f3893a15a42c8404d9bca12b483a81bd040201341eb40958a260eec1ef406f94de417c596403f8006181c01f90c50a92368201fc003007e07cc1e7857b0af900fe0f980950006040c015806f0a82144c178803f07be1754240848d01e607041eb40f38b2611ac5948533160902560f982c10006040c03785410a2600fc05a83df150610ec4f88481091a0bdc1eb8729013a378a037c57b1b2500fe31d855480070fec04a84051f2a127404a84050886040c0f9803f0afe13d400184b709961ddc3e282b702820d4c34385990c1e118c684845f0cb6194c209898109c601bc1a48295004a05cc491403f83e6040c24e858d0756110c01f8003056e03ca001c5590aa6000c2dd8d0908c605e2079c9fb036216fc0d180f308d613346ce8d231b36367c6aa878105021cb43ca848f05f503ce2798b2d058610aa04ac443098202540f983311f2a0a141c8849d0902040c684845b0c1e192c76c814b0abd025624e844301e613d425b84cb0ef236e46ef857f0982040c10c82ed062a364c04a846b08ad08660798443195a0f7c240848d03e602d424e84f5096e132c3bc8db91bbe15fc18a858d07ae115c04e846b1e5503ce0f9821901e632b210cc4c102060254221803f1b2611ac24e82ed070608640ae840a81e70f7c20a80b5088600fc081907701e60f4423584cd0f021cb47eb812700fe098a1e8c48d09020e0c2c6856708920f422b3c21909e733b420543838ace0e0c86f840a87770b5424084130cf20eec23843df8206130468484f308b500fe24e83df007d0d5e1ab8047006d138e68d86e509c61364316860b0ca516b60528ab88af712742bd8a4f15d237b457e45a58ae2278a20dd0c5083613343bc8ddf093a1674523459187be164426683ff163116760a7910501c22aca2cbcabb029e292a2c8c7791bbe159c82f85908ad3127486d857b07be15a22bdc4010af5164e21d84010afb13343bc87811bbe36e4396857d0b02417c53545818bf63bdc4f4457d965217ec510443b95060b044f882f70e4a377c6dc857d15d23bdc5274301893a10ec20d8301063312dc18c43019576292c53e8a0b12a2053c0fc827f060110ee24e8581096e3bec3e687cf0e421cb421d84ca8b0327ec2c8858103ba3e2c14189288b032874546858112d1164652d8f8b13d916060b483088afb2b840a78a508633132c0a0831888af29045618f9708ae15f22bfcaa7147e37b455744f5958a13d45254219807e100424e8a61144a2cb416e814d204e085c10c90ff0afb34ec04e90dc89eb37b456c443b87fe10ec2fd8a0c870712dc24e872b0e42132c27a843b08020b3c1c18ada8af743142358a5f02aa2caa295c2d50bde14aa2b9c27d0699157e2af85699562284c7c58ae28acf2c245628f8b1449157e25b8df321dd0dd615e83748aab117c2d98ec50795153e2b490a884f32e1c13c4549948e2b542ef8ac08a830bc42bd85870635149e2d3856c82d743944c0816a89cf0a2c273450d89023a4a13cc1ff04f1141e2a0847288fb02ec505426384c61332113c3391d76141c2868e9a80030004113445d85be05061729100812b161c0a0845d0826025430585530ca511d61768474883b422420e8738818731cc67880c31951043e087846288a310340c9842f0656444a20ec5910afe10ba20dc40115490c5617f831488170bfc51143bb8b22182218acb0714122784500831513fd0da61c28a0086a30bfc4f443159dee1a8427a40b985aa3e1205bc369158e002405b809114c602e45138b2f0b1212b42c790830b7219d458e82a70bb2178c10f8081152e09bc20d40b98122298c15e82dd01763e544e7819f014602e459986610b463c6476383430e061bec10640b9870e3e7c05985cd0b56169c030858f165d02de1b48ac700122c2c1fb80a50ae21b643619021144e02dc5b98b32816f129405285710db21d341dd856f07ee1b0c8108a27073e0ee436e809114c6237433082df097a11f459781f320f2273c58e880906a20c4418a840b01a20a0c05c80b708a1106e1468086877b174c085436986d210741de841a898b40f40ea818521f613121dec49d07f60ef220dc369083a153c5b980b30b323cc414b898886d300247ca836883730b040dc43bd8cfe0dac20d4369883a0e8420e83bd06d22dcc2a743698a4e02c41b480b307f616fc6544369961e0da485f89d0877b07cc004855507f612742e982c103e6045c1de441d8012107455a8f950a91083e37d82bd05ba067c10790aa883b002424e81cd0eee1de46ef874b096a12740528f93029e04bc7a08771073e0a64521856f0dee1a0c20e8abc80370b7c00d441b883627422abc5910afe01822aaca291f162c322a6c53f0c910f9e27d83e68a97413c18e4547858e04ca004c00916622b2c1fd854680430b740104547893a0b048738b39096a1e4c16d8a9b197e2cd228ccddf0a3115160b4868489ab0cb421c400989aa15142a3854b16660b7c46e82c303a2197c04890df14c61c8c39284bd0f8a377c6dc86890b3e166c2538db11f2e36f46e7809f04220024351871a8a97152c59782db197e2a5a26ac5450a8e15340f984d505be153e79889d08a9b2dcc2a3c5470122298c2a28a2705ba153459990970331153616e854b894e024453182c3204e0be47848ded04b6) (ReplayFast.packedGroup 6 0x4241688158834b0ac414283910ba60ef423f81a484f30b4c2f98f99051607fc37941a58bc61a342d5806082b70e441588f9f016614dc03441599b72377c2f541098cca0b4443f81a505d607fc7dc815b02b2045408485b304f20f2a10dc2a10435004e83c80130b0615dc03d4287940e066456b428185b61e4a13ac6db1e4908d625584ec82db0fd40b64001846a0002018c0ed09a900be018802e84c3000c05b42078c4a081a11fc2e7047d00e627f803884a70b3c129424585b60c5a113c49d098d08667a689b4840328743ba899083af084c4d841c7889641e20e1c49b02b906b616d82dd13f1069e1d381ac83430b1c683418d964204ca0bcc047067101de03b845e82db12d4773414988e219dc2558f38825319941c740778826190200fc9811db209d2008c01f0022429c03b41118cba02ae1c9839900df011c87e403f815600fc0c581911a51019e239850718c606346a4404d9ace060c6a7403f82923502002c3230725000e01f8003000a07cc0268067007d017e56c90d71f2d0136001805f007f05b403781f3009a0fec01f404d800601340b6806f0286144c178831b02220fec1e78d92822307cc2c68129218901360f9806f07f605b4088816d00de0f3c6c9804d218905b60f9816c82e70b3c0d3416d800601bc221828f20da05e4273816d0c1e10bc78a84b108c605cc6b68d55031616f46cd4173893a05cc2ae8403034105e60018fcb00de110c24e817915b214ec55d41c18982040c23a403f807e2b5a088c49d039a1ddc3bc8ddf0e9604440dec2ff15ad068624e83fb0341069e3e4836f0f99068618c8a0b08fa29f425a816909bd05ce0b9846b06d243aa0bcc3fb093a12dc26587770ef2377c3a583850223280408889fe82e727f41c28ab0815b12ac056416d9a12104c081845f0a1a163414786570cb617dc2ae85530dca01840068463066e16ec2674143834e15e2094c40305a2056c191855b19aa3fd41cd404d80060b443328513009a02cc7cf9077044e12bc2d3854f04c2113c2ad8392821f14f42988398800b12a4206800480cf000c20680ef0206342421881c300ce043c09481ff05123e6a094c53d05a2190483f84e90406091421c85b502b23a741c081c70b91043e684853d080a0fec1ef8d1b1db2005c0614067881a342408184310a7a03f416885130a8218cc83b807519aa019c290815b0a4e0182002c4c1021e103407781031a121ac43da80050861017e20680ef05260a3c0818d090862017c093406f83e60b0424e81cd0f021cb4001806f02520b0424e81cd0f021cb423083fb21ce28d2094c3dd08c20be416d89f680df12740e687810e5a0b0400184e700de12740e687770d9212d41fd81c080df27ec17c404d89820bc4348852d0165000e001804d081a04a403783fb096a127416381cd0eee1de43e286c91bbe053c882813301b641642d68d090c1e3d1c0e08a711e16165a026c12900de0134097c49d039a1de46ef905f158101360378129096a0fec00181b1093a0b1c0e687770ef21b246ef8db9220a417c2ce813310e2027c0e08f95009a2b0c0b9866d0bb2176c2ee8211025e29cc318850e825f1984171841f0e36166c2cf81a0825301bc523806f07f6127425a84cb0eee1b240e08a4b02e607cc4f04111893a12d47c980a5073e04bc14c816d0ee101be1fd806f000612740e687770ef21f146ef85711b52036c094840d20b2050c0888b18828712740e687810e5a01bc3bc8ddf0ae204a40018da901b6416452c8359020e2a22094c49d039a1de46ef90e1013a15c43c0872d00de000c0a1905f020604a40bc81bd160905e66ef905f1652152c5954129893a07343c0872d06b21de46ef905f02061ddc36484b50982144c05a81291521050e037814302f106f62ca84ad1bca3ce475b840307ae0f5414e81bc82f329b40f98350828712740e687791bbe01bc0a182d50ae216e452c4143893a07343bc87810e5a36e40a141298c7605e409441438982297c535858102860a1c51e414385b60c5c49a406f87f601ba088c1431a1101be1008003093a01bc0eb84b5039a1ddc3bc87810d92377c39681110ae2417c1ac8f951509075e16a8103083901be24e84b5039a1ddc3bc87810d92377c39685711b520d6406d806f081a41647a38a8b209e070418e8a8c80df12740e687791bbe1e04396835920be36e43bb86c9096a07040aa8a9500de18c4146852f03ad044631882e9209204447a38e29016a06f4286841306760d147b4852b07de155c03082b30b3215b2100c49d039a1de46ef85710402110c7ca8a5b02e607cc2d24201893a07343bc8ddf1b52036c2b887770d921f1426084b50006040c0e08201081a370c82b860f21da296a100c49d039a1de46ef87810e5a0b0410090e700dd08062fd90df03e627b20e0c513016a040c31485b302f3117c2cc833b07dd03ce2068f4680070fec0014095812a4222001c003081a130401581a301e6040c1ef8d090862144c8248cad0c1e14f476c82ed20fe05e418040f38006068c20684c108863d1c1ef8d09195a183c17680f30601068e255828482f312a4889849302830f341df80c281e712a408780958c5a1142001c3fb00050136562905f149500fe0b98a0680070134001803f1f2a106a026c1f3007e01347ca8404809b000c01f809502060b542c5804d2092)) (q (ReplayFast.packedGroup 6 0x377c1ff80231dbe3cd44d0404d8cf6013405b84b304ee06ec24e80ef0bfe132c21c87790f023a0c6ef872d1dae3f5c7f54277809a02dc266877304cf1de46ef87770f8a12740118edf14f20dac4d2421984322aea127ca850ae229ca043c0231dbe021a0ddc0b7166e3e7423282df093a36c44e540ad849e2cdc7ce849d06d62472026c67b009a0fec13d82ed195a09dc05a82d3050219e2026c67b05160bb465680bf017a0c5c07e81c1015a040c0938089008a0fec69d8267009a06ec0b990b3218901360f3804c851703f41768cad017e02f418b80b502061014044812704ee0b4c33c827b07e60a0624e81030a1a183c14090f11bb6029458c4281893a07343bc8ddf1fd509e62e2867684ef0b4c33182ed044a078c15c4267849e05cc862801b1239093e26682498ef2377c79a891c848b190c6cc8d531ad6093c043423f9a4236642228d92823b047c1228316810f3cc44d2406b810207fc145823f010e01ac08e8ea0848b05dc03e412b847e17dc2f3812b023a01ac0408ea08483171c2df90250ca903a60748122844f0d8c6c3420385660aa4101421385660aa475f41899aaa062463b4203a1b240ba034c2ed1c1e01a4120415b9a76016667e8d2108a60164639407780ee116a03cc07902b503c620680f08403137426c864883fb154c2de85c31d4201820ddcb0508d62b7a0b9cb2b08d62bfa09bc3fb099502a6075812680bf3f2c13c401d80be00744f0817313fe12641ff81371416281c0dd8003040202dc4f7845d015106ee09b8a0b096e05cc4ff83ff1e5e26120b9c49d140e04dc50584b7069228241678f31130a080413089ef08ba186476f91150f9205cc1f984011b72280412489fc826f0dbc503405f80be0074523805f03fa06ec00e8cbf0166069451c8599149204dc49541bb80be00740dd41fd80be0074109899280bb34ec6c88d671b1e33ec28d805c83af35f46cd8d3d0e6636220dec33d1b0106ee17f8a4a82b709ac72b85b280bf007402f81bb016e06f40ad836f03ae07f40878ad50a662ae42c6826683fb056c2598ad507f602ec299822715721ddc2c686c90f42099c55681fb867a09c41f5859908f607ea0ebc1d706de06ec05b8f9d093a056c2598a7915822b541fd80bb0812197c26387770e021e8437b894d02d2076c2cc83e503f713c42d941d783fe0a2408081631f363eb41e541bd803a017c1b781d68377110c00181d6827f156c81a413782d20c0a087cac908d22ab202fc01d00be06f2084c33d07d611ec275405f803a0bfc08482011f962b641688003051e127423e83fb039a1de43bd8ddf1b723bac361805f1b9e080c06785d912a201fc0428ab1080607ec08786488213084c4da40e9826e03a2071c4910375012e27d851c803b04fc00e89e9027e0074084804b04c212740e687791bbe1d642b890e1143202742568de50b2a17642ff8a2108ca1024213830f07b20e747a2815b1469012e02583fb01c5042609f801d14660fec25187790f02377c39681cf038628d408489f7048a249a0e7cf351319012e16982b1016616ac03490070ced008e5958fa513b500760258261004600747e5849d01723e544f281a513c611944f684f70ae100761308fcb01723e5416e84b31f1600742328a54829b12cc79740e3893a0b048738f31132102a630c91148097008c09f804b1306008c24e8f351bbe1de400d89ed088607f405b89e508ca0d6a025c2ad016e17cc147827901520d248228a0d13f612cc16081ce804704fc07189eb029a260c130804b13da32fc011404b9306098416f849b0096070c23283ff053d053609f80e313d6126c0a689ed088632fc004802393be0fec011414d85be36c2071c0e3040209841b789fb029a0a04161849b09663c243b48793204e10b450e846908ca0fcc2ec856f14263f4c512420185a20a3c17481ff061a25cc7dc807a829b28dc16f82c1093a12cc78490e70ed2053450d840108ca036c2c68a11030a288a071c28f06d209dc1c2800909660a0410089911e66038c23484650ade284c1338a24870b126c27389fb050236c44c8428187f6070a13bc98f057e006c51b844304ee32fc0048a2313f212cc1fd84970501077e31281de853f0b0c25982f9204e10b439187c5053d0e0e16e83fb134d0a7e27d8f170d12184414f436f851e0da6836811686a70d6c3a7827086a31da41ff8465161104fe160813e869312b4782433f8c7218d4035833e868b12a421a4341851a049a19fc3d50d960cac28241d38dfa074a19dc2d705710ce66388d4506ca319a198d01921f90816321907f0a7a10c2085c4ad0b1219d42f185b9054a163c158810b2086018206cc20501ce036218dcc5501050a4e1588f9f016614dc28a414785620a4c0a342cb926607e449e420f9bbe0b2c0968477041d0c6618c8a64846b00a40398234860f0e7c33084a501c2102418386bf0da61d5c3e487511dba1a2c1f683f1076611042144147856214540328583028e01c20dcc4a503710a76160829c863342f44bb421588be143410a8470862f03940758028862b41bc53441ef83de417a0a3c1151cd105160a281470e350c1e25c8f1c855f0abc391830185ba0c1a126c2cf04990a8e2538db08543014c14186fb07d10a7682f82830edd0a6616482a2852b183c7cf429389b216ac0414159867e0d04242410983fe) (ReplayFast.packedGroup 6 0x17340be84be801700040ff828902020414176800b04e6049c07280eb062e11d409181a90912122c04d8023016219742ac806a801700040ff82890202338c0ba8163001a049c1d6863f1c6203bc07584dd037605846b68c771a46368469e802f06aa0cdc005401b88d2006a011c2391c8d006e2328040801b040c05480388003006c147800d004600a402d8029001a006c01184b5016e40e414782ed0cba195c2ae8203080a00ac00083fb004d00ae17690d3024e09b42de81f0804f127401a84cb08ca31bc0134029801a006c01180b720720a3c2fb85e70052046408f806f0f7600ec2028db7006e00ac71c80c2805702dc32d854d1a2200fc860802a807712742ae84b5016e196c2a68423007e0fcc01384ca80530134006801b2072008c2fb85e7095e0a3c176802901ca03ac08982390456048c23a8e0f0916018415c85530352196c29e811c805317dc2f3808120720a3c17690d3024e00f407f813901ae00a405781f10a9a40341e2402b806a119402e402985da08dc11481611c1e3aba011c28f05da10fc0818cad007202fc07590d300d2011c022840507f6364c6bd8d3b19fa140c701835706e21b946ca401b801a006c08d81250242008c01480b70c8600ac8078439009e11d4243847f086d00a605882ed195a00e401480550076103419483de807700e405882ed195a00a402a803b080a092c69781eb0b9100ee01c80b105da32b40148055017e0d5401d83fb05da32b421f8d3b03ce016201dc38d0702057422f817f004900a617681e30459008e00d8121024a046c00682ed044a08cc1178e0f007600e4011900f0c0217b4074847500c2121c23f848b084a0ae419a81a9005205dc1a3807c80770134058800f00aa0ea4288803b016e190c011804f865210140614023816e008c027403b8982173c1028dc28037006c01d8039005603bc81d404f8376099c266403b81d6090c022804f024e040c015401b801a014401c801b01de047c11d80230376443c056401b801a014401c804d01620bb4033801b037618042f680e902c2020405781f100ee37ec01d8f510b91019e0068051007202dc25a8643093a02c417683f3080a132c0f08267201e18042f680e902c2020405781f11c56171c03381190112394423a4067a21e3ff42688da50882362a028c04d001a02c417680eb00a202dc32184b500ce021c08c80c387f608fa043d0d300ef0fec061406781d6127405883f3080a132c0f0808b04ce0ca48188d27046e08a42e381e500cd01462608103195a01a41ef840d219201da00dc3fb1b25003600d800d04ee0a3c028805b823e090c022805a80a3013400d9039001a09dc05b828f00a2021c234846500b641145758aa707c22bb2043c051009a006c24e800d04ee12d414784c90ef2377c02d824301b62c84098405b82c23a3c100865880a3006c006828f01d6084c80f82431d060bb409390d304820f542e1865c804f1de46ef87770f8a3cd44908edf12250036026801b0bf212742ec8051016e003423281cd0eee1de43e28db91b9e2a4c76f8b2c801b013400d828f093a12d400685f702c21764264802700b635b469e81910306366c01d8d5480b7058488740278ef236e46ef8f35122a0e2c48f400d8036014405b85f90bb20134006846908ca0104045802680832bac7f689b8801b03ac00d828f001a02d4869807f07f6098a006c2ed001a04640238041027a11fc24483fc801b006c02884b50bf2127426487790eb2377c075800d016e17641478127004e3b346b68c771b12021c02d828108120d74213408798ee06240ca83c50a6a366a013c00d0806009a02dc7791bbe3cd448c4051851e0bb40818cad007203ac034812707be445c0238481091a3f3c1e9816f19b900e607e81c0805712d405b849d01e1006e1fd802b0036403c07786710f6a10e42438e8308ea046c76b401b893a006c05b84b5010e132a00dc04d00560eac176820b087e040c65680fd038203ac0ad812502ba062c01c8173218a006c0e189d8807333fc6918c771b42034c02d80f70d9e187401c8d7d1d06079c028418b86aa0c940c584031b2e348467e8d7b1c6a1abc727418b8806364a0aec49d049207320adc0eb024e01a4626824280570fec01540f183761324043c7770ef21f146ef80868057056c07880b70c8612d40f0815d023604941128233045e08fc201802b03ca171c012415d809a056c07880b7096a07840778219031611a40ae418b9b2635b42e38d9b032a062c0c88c771aaa187c69e42198c86100c0c28245047e170c7158f7682bb12740878afd02ba2bfa0f0c49d0492132a078d00f01e207020adc04d05da37bc864815b016e06ec0568219024a0894119822f184a0ae40f080508433364c201834b1ada368c6c484471a4603fc08c83c50311056e02690c91bde0bb421f84c1020632b407e80bd017e402c0e0831700ee0494119845f048e0d54201815a80ef01a4123807680d3022c093404d8cc60b4c02681ff02020a24082887f19c606a40ba831700d101361fd828b009a40e42f98277016e0a7c23280358966127426587770ef21e043e28ddf0e5a093c76f8971006a086214fc28b009a17cc1479045080a364a145c34900990a0679a891684ef0a3c260810301fa11d40759067048501361fd804c804702dc25981bb093a13243bb87790f8a)))) (q (q (ReplayFast.packedGroup 6 0x12cc24e806b001e0f0c003846f0bea09ec09280650ef204da032cddf1b72441433680db042210e4032832b004a2512003c94714e62acc00384a280d7282453d806b129d00e60378001034600e2037c06f00023e5401c406f825e000400180b70966127401c820b05aa2dcc1fd8f9f0166132c03785990eee420436480b5052e05b450c404d93fa127488285470642036c04e804c8007000c0004039811600e404a808d864e128a01cca07012a000400180b7001e2b04259849b07862ae410584a30eee1de436487a11bbe00e4556810f011902560008003016e082c56a809514663e4424e860f039a1ddc3bc87810d921e846ef872d20be053c1ac8b29162e2a8c01c908115fa02d42348108812b0af4230872b0e4244841328b2915fa0af423087251bbe082c24e8f8b00722c5a046c0bb03f5022e0f98000810f0a3403d8fba80bb01745624083851a01f603d865a80f301fc1ed40778796046c32e40759b56151a039c19f04e90196163820b02a23a1c7df806480df0e442c585cd02921912036c46906a500162ad8403000901a626c8403027d001e26d84d90eee1de43868ddf00d2001c0999105032611b2035c06902d21c4438280bb03b501a613f830480cf0af477e4065a0a6441202ec465082d016e17582b10d260c6c041847f0b0619d202cc26b1f3d015605c800080a30b043c0804f0e5a0d6417b82831281013e16387791b8e1e02024c2bd1df1010e2ac81fc80830b1c6fe403b803a279a01cc321220a151c06d809d00723f0c285804c80733f0c82b840f0c0900d61ff8f2c804712d4011402f83d24482005c2c502a6002a008c21b036d003e1e49120801709fc10e4007803a417c50040018082001c17884c30cca00bc000800b0a26040c083840d08b6004483b852900ea148410480c10252025c255833a80170fec0058007016e00d424e800105ae12cc020801d005e003c853803909961de46ef814f1e4a270a01cc0491f3d003e00380b7001602c401780011f820f2c080811b00f201141e7800f012641841cc8a82806b002c00384c30cca00bc25582b1052602cc7cf82ef0ce6160c2d583130a9e43cc08983ca801f11a40de400b805e001c00580350a25002e1fd800100720b5c00382f10cca00bc02080511f3e002c1e590a720ee339c027400b800200bc003803905ae01047cf8051003a02dc25984a905e2130c332810101f603547fc905b1ff6010c07182b91f820c4c0d7811b1fca003c0b28c4b093a002c01d84ca80a3045c2fa85590656161428b8ed10871013e02183cf067d01367e786b080930bc433282b503da02ca022c46f022d010e82d820918b101065b98006807b12a421b843908220cb423a4039800e006c0174031822603b40738474803716241494007805e001c05b84c10206370c01c8031007a0fec24e860f096e132c87887791bbe3cbc00d403d805e001c05b81c7007900d601a840d0982040c22d84a907be01d406083210806407201ac40d0982040c22d82ed195a0f7c03a80bd006900fe20684c10206116c6e1853d0cc61e0c1d18065021a444c1ef83c119560a9407c403180720fec7988030807b13040818dc3081a116c33184ab089e00f482480d907be01d404c8234807b13040818dc3081a12ac102843701da039c23a81f4806312d40184039805e001c01c84a9000202dc2608103081a116c6e1803d209203641ef80750642415c0868345009205c467283a5214100f60178007016e13040818dc3081a116c01c84a9040a010c0869113089e0f7c1fd8ed9028100e605b803789521304081840d012a0e8c3c3400787f6053400384b3000200c401b89990866270a01bc49d005e000401c82c721ce00da01cc49d132a264c1b690f109ae266a018c49d0002271c4ce84210995001e1fd849d007200040038999058e276c87389b0800f127425984cb0f021cb43bd87470ef236e46ef87770f8a00e401784a907561064000908303420634098809d013e028401e865f1ee219b4126856f09f61764203848708223f3c26280310dee0c3c2b185750f2a1e6c3d4803f01ba413c2ed80071dbe0bfc18e899f130a040423a4007901a26f4277815908d2001c1bf403f933a264c2f085cb21e100f600089dd133605544d9403987f6053201bc001135210cc4c94029893a00a201ac07320ad00be01a8039006e0074017849d00760732017c02f088600dc00e82bd006a02dc2598f31130e127416e830a806f2dcc0174035892e00d401b801c806b00d4017849708b200dc0008f31133100ee15e87790f02377c3968461039d00d601780b722421de46ef905f16e60072017c02f006a0e8401ccf31135500d679889cc805f125c0178035006f146482f403580023cc44c9402f805e0b7c25b849706e500be24b80010a3200ae82f8fa5133900a61fd8154804f3b7c6da83588047119424a40018416000400e401b9366406c4d4400d89660e52005cf31122900065b980010512002c08f800d0036090c765865c80370134105800103fe002c0069039093a0a240808ce31fb60eb425a80b7020a0f8c15d817502c61764036864b0036023409580ab07e6132c3bc8ddf1b7219b41d8401b808e022c00d8d6d1a7a366c0c881d6801b07fc144811f0202338c0ba8163001a090c02287bb0072389a006c1ff05120404671817502c6) (q (ReplayFast.packedGroup 6 0x3c204dc053024d006e0bb801d0136006c0598f9f0b720e1c00f8f390b32173415d85d902c20bcc32287250a26377c05a81bf068603ac07d821f01c5026e0bb809b003a0bec0148725017e03b4045818300dd02fe17d87230f8a014a018c30f0735002e0ee8140800702fc0a6816302520074077827f03f22dcc176809103820b8c08282bd078e1c8c392829d0f8a1c3438d8ddf0e1204340ce8571029200dc004861920a2422c861859901ea059c0f981f101d204ec00580310005058e05f815902c604a4170801d01de09fc0fc8105057a0a741e381a1021a1c8c386825501ea183c84480090c323e7c048418f817602820c6c0a50146039a015c02b0211062e15e81838146083a0a9ccbf003e32fc00a817703e63f3406c4135803a053c07840e1803a06ea04dc0e50142338404b40538332026a027c18b031e06340c98c68802b00740778105020205345b9828d012202fc16f8283002a0a74392810d1bbe1bec0798571016e05240f980e902be028c0a98053191e013c2b790fb098a37e2053c183014e038407840a78306029c070c4a50479029e0538daf0dfd029e0d8802f014e060c252801101c2046c060805303b215bc0829079003d004616280110269060e05383ab036209ec0bb801d02da02c40e682c5038e00bc2528183039e04d464186d90dae1bf4385820d03b2088408285d90026046c822833301fe0c4464841cf82ee029c10b80e11926046c2f8810503a607620c1c0c11d063b4476a8e7b1d9e10e40c180e10235071e0e6801d050605b40e381771e0e42cc05e41cd803a03c415f8f4d1bbe1c94078816d02ee32fc16680ec838f06c40fa40d581aa00ec14180a08387070c05082e5012d070e16f82dd01150706330865f012106fe01d905f022506f6160808b01da07bc0844131858215c409880f901c204820ddc0f1023637b40824047808e38120d7c0c10186035c05c905f00cf378403341ad82de0a7409141a982720a7408e41a58ae204da0d0c2bd06021c3c1824195814a02ba0c9c18f06c231d20c8cd3b21ee33ac62b418f831606341bb835f18d506361bd8379044d062e19c8d4506fa0d9c6c14187830e313c0ca8d36830f06440c78c6a80a3351c0c380508313425c3438523094e0b3c32f90d505f2096c2ee87250ac212846ef824d0f2a3e5c2038575075e1afa0c1cc8b190a065462040118db21b5c37e870b002105de00e817682ff377c16080a31f8a083c0774169814205a4097417d8ac20f9a000c001062905de000831882e70004165417180020e220b7c001063d05b6000826882cb00048434163800206fa0b0c00120090576000885682b700044c54159800228ba0aac0011031054600088fa829b000459d414980022c4a0a0c001162104fe00088c4827b00044fa4139800228ea09bc001150d04ce0008a80825f000453b412b80022a72094c001153d049e0008aa082470004573412180022c0a08ec001151d046e0008abe8227000450f410f80022c8a086c001164904260008b26820f0004577410580022b42081c001156d03fe0008aaa81fb000441d40fb8002265a07cc00114ad03de0008a5c81e3000452240ef8002299a076c00114d103ae00089a281d300044ea40e780022702072c001135d038e00089c881b300044e940d7800224ca06ac0011249034e000891a8187000449e40c18002252a05fc00112f102f6000897a817300044b640af8002258a056c00112b102ae00089768153000450b40a18002281204dc001145902660008af8812f0004569409580022c52048c001167d02360008b3c81170004518406f8002275a036c00115f501ae0008adc80cb0004526405d8002283a02ac001137501466ab8d3f030635ba027cd2d1a0634aa016c2df005901368208f96801f01ec007403980022cfc5508a690ae62c9a01ac00114c900be00089af21762912014c0012161008e0008af6804300045028a7715a615144a5401f80022b3a00ec0010121003600082d8800f067c22a40038bb200f2000c08b0006098400040038042000c014801c80070004010800d0006007401a849d039a16343bb87790f8a377c76f9105009a27bc06d835508d20cf408080071412413c00f8a06800f001c02a828680430034001801d000e282c010808d146d007e1468341003e358a010c003000e015451a400d8006007424e8021000200347ca8023005e0b7c511804f039900360108003093a007401a800d08662852006c2df003a0af40064035886627fa011c3fb1412008c500402180060074003802f1449000e17f8002801f04042a840038002098401c8383003a00e40008261001e12cc798800307560b2424d865f000e224456284a90b1a11f40e687791b720934336866f080e12342ed85dd0d7e07542b18ab10aea01b43ca85a10941000e00e80390592126c3358003001212cc0108034807300e4028801d093a0af4010405180a200040038ad921362b5a028c01d000209840038ad90a12017201cc01d000e12740008261096600e4028837507fe2c6c05c8b1880a30af416e84b3093a001c1a883748073000413084b3003a00d600390d71576127401a8546800f001c045801c800f00e465f8b73000e02340008039034a12740d680510399001e01c811700022dcc65f81811f3e183c0d282c70b0e1564059859904c2) (ReplayFast.packedGroup 6 0x41841e78f9f200618ec1358012800b050c7cf863b022a09ac0024049997e007a01fc4bd05be1c8c39287c51bbe36e477d86890c2600c6291859b005b373c7b88fc50095006e00d840480570074006802d000605b401f84a70056040c07c813706b21c946ef8547013202a40198087034100ae00d802b0aba007400683f7006100b60158cbf005a02bc0608195010500b6015801d197e001c027804907ee00b4081404f803600ac2ae801d197e00340038031020603e4016c149012a0a0c019802d013202a2018c39f094a02947c986d90d861d3406883b900fe00c2015c01d010a0504027802b0181013e042814102ee006c00bc01d001a013c7c980a51936377c05880170392072c0e2872503e6335404482f2810b0fdc0a0404987ee03e200dc403003609ec02482fb0806006c04280930e4a377c04c8f9700060a340a0409983e60632049c0af0092007400680a901760504003828d029204dc01982af010f0a5404a40858806006c024804f803a09ec0068ec0809300741f980c1020600ae03a80a50091006e201801b00560294081402b8806006c0ca818d003a00ac07c8141009e07cc054404f800e052416e8033053a025402281208057029400dc01d0806013c03a801b005501d607280a70205006e00e8403009e006c05882831945013e20183f3010a01260f9801d0092040c078818f094a01d2024c01d001a021c36180cd016a022402487251bbe013c05d80a880930124179902301a902260b090810385021e36c8729009e012607c80490151021600e800d07e600fc05780d70182129403a80b52102020e05e82df0371020607d80e30f7a03a203ec00701c100d63358177003a007c095808d006a0b7c7f08027097a425c343817120ba02da000c165012a00040ee407b827237b408e4071812e1864097406d8b9a0074304406b82b20664048406784a20bea032c01502b1003e1b8800e80c30214007405f87f2003a02ec467001d01561b2800e809f15c409a404781e204bc1a6811a808309c40074019812600646238c7e8053052c1cd800e80470cf40074019818e031462140138732013c007c0ff0032004c007816f1f8a377c011872506b204cc01482dd1e0e0172014c00f02de3f146ef87252129004e007806d05be004c1518098801f003c00cc0990027001c011400f8cd6003c16d82df05ba04cc036815300b9003e0118055001e04cc009816b020d004e0118055001e04cc2538cbf00da12ec863816f212e1a1c307802300aa003c099828d0cad003e0b782bd04fa003c05b801303e6017417987231f3e1c3430783050159004e0b7802700d9003e0b78573024609f401184a705fa1034036822303ba0edc06d80c900d5001e3358003000e162c14685770b060ba4080800f04e601c40ba81f4800f0a3400380130ba600a414284831fb201842a9807c802700a400380130b1e16e415382a505523a8402380608027006402085ef0026020a023c08703e9010600380130b920a3482284048033001c00985c9003209e433a82a90555006600380410902069c27080130b9241e402f80188083001c0d384e10026172483c805f08e20aa42b6848d0033101400c811f020238b40444019880a010400c81010681006600c82b708f101061cb90fd051a040402340138052001c2ac855300260182014c5e3040e120433a401383ea0b9c0d5856d090619d423886510c960a9c7e340078b7a010433580030026017c27285bf0b32198c15b828d0cba196c2f780290c1e3b8c03d80070ad6013c03282d5050a11fc174864720ee400a032c66b00060a34040865c800f01940368123020e017400384bd05ca02ec1838f9500d501063358003002616fc033839300820c8c1468110808316fc033866b0006004c1c9839902f201047ca808080cf019c7ca8387010300a40fa40678cd6000c03385ef051a1972033c5390cd6000c00985bf0082178c014806100ce196c0fa82d50102085412f825d1f7102061988ff280cf18c41988422808319ac00183910ca601ec2d481f4800f017402a806d0176001a014c5ef09f9000e00e8003001b0b1c16080f08007000c006801d005200fc0208137020603e416d829d03460482020c00d003a00fc020813901e215c46f083c68083000c0068029003a00fc0f98041025e069409e8ddf0e4a0122020c0a51f261b646ef86c30e4a0f1c81180a0807f05b406b80c3015e03040338f9280530074014802b81a6029c057402983ea2dcc00e801b005205b40c6802b014e040c0b282a1053a15bc0909079028100ae07280e702ca3f8a00dc0f9014e03ea006c0030b1200740b68041001a006c7ca85b90b1e042c1c38029054a0aa40b285d90bc60bcc3928ddf005607d4040826f00c2154c2e483f3080600fc06b80b9043e030a01fc02905e61ca437886c30e461c340d481ad010a033c06880b5195a07c405b81670a7e18640cb8da704ae06d40fc80fa803712b401f8b73050a006a01fc01d001a01040b68165035e043c14e8034801b010400e816d0b12420c149803f0522059405b800d0c86369c5f1809b005213140af82f31a661c8c06c8023036a06cc650871b222e05cc0428c60813705b40f982fb0e461f1404d8edf01da022c0d080bc808300740209083003d0106078812f03f205b408d80411f2a00ba014c029058e))) (q (q (ReplayFast.packedGroup 5 0x34254858d207a12e401c803b0116055486a90970d12176c0c44039817600cc02f8039019e1b0c39482f88073018405e4031812e0284081818f0b1a168c81e805f00821d443aa8ddf0d8e36f401880ce802b070c002801d01e6003405b80151f2e1b4c36c86c90d86013404b80a1031e168c81180cb008201e4081401583860044002801d001a040400380ef020a056400a81490b1a0be439287291bbe1b0c09680db0682061403f805f01a100560038091029e1b4c36490908023004400e800d000e070401c8015014603940ad803300dd00e6008801d000e0244074810502b2067c0bf9070802b3e5c3698ddf0e021c9400a90df0142412c07240159f2e377c39286d90dfa129c0e180ed012e022c03782f3041a01ca008c00501e60074080800703be0054253801101da025c03780bd050608f2008c4a7003a02dc00885d921aa030407280751f8a028c36c81570d8615bc262805f00c20342008c4a700ae003401e86d91bbe1bf439290df01e203040728075005e028c01c81b701b6047c0ce801107b6010c21e87c70046061a01ecf971b7a063406d8039889a00f2018c0db00fe0d0200dc01500d5001600d80030cd60384002801d003600c40b280388063000c07680fd01e204e416f803121bd00e600d80030cd6007400280391bda437c09f811d00633c2401f401b8062007c002801d001a006c018817703860bcc0de87230e4a1f146ef8199037d00c600d801d000a001c023803101de03b407880330075011e084810d023600cc0894031800a006c0e1801d001a417c6ef872505f201f200dc01d000a006c01880ed021202f414e8283053637c40468007012100c600d801d001a0b7c018800702ee0bcc3928ddf03e6011c07b8fa501f5011e82f810e80630b7c3308015094e435486f8f090e461c9425e87c5028a377c6dc8efb0d1200962e58030803701f400f4005803a001400b84430036000a002c01d002e05b400e80170006011c00e80b7002e000c00d811716e6129c335800d02c20bcc3928ddf026206fc7e28f9700d20274002808100ba038a00dc4a70cd605dc0b8801f076a01ea002c58d000a0f3c1ea4005800a000c33581d1030200740b681af1d0e41847cf804906461444197801b00ee400c012401b82da006a024c16d000619ac08b806d003705c414880511a61005e0028cbf02ee012400d802b00be005c0a04005997e05dc024903f0092007465f817716e6001402583f3009e03646ef801d0092062c7e281bf028e0192027c0fb007602ec75c83430e4a166402d817e809732fc0bb804905f632fc39486c301b2028c84280cc800b2dcc8409077000a) (ReplayFast.packedGroup 4 0x2c00182c3001a00740b682f30e4a36e46ef87230e1a001c00d81c1000a00440a88127000215c46de8f971f8a3dc46e780370532037c04f84fb0bb600242b280170c3600b2008c0250016000c161800d003a05b417987251b72377c00380110012009c78b85250c2e18440ae85711f8a3dc40be8dce8023002c00182c3001a00740b682f3000e006c0e080050e4a377c39182c3001a15c41298145095200fc00840258016000c161800d003a05b417987251bbe1c8c3e2801b000e001407681391dbe002401b857101f1006e00282b50886003400e8005000605b416182f30e4a377c5b9811700b217d42ac85711b7a197406d81250872004c1958092801b006c16e82db16e6003200dc00b02c9005e6ef8dbd01ba0a6418482590aca018c2ba84d30a0100563608f968023002c09b400d827a002e00b8011011a002c008801e8017003400a801102ee0b7c0054015802205dc18e87230f8a00142c4801501b2131405180ab00be0184033401583e6014a006c01d05be19840088177001a0c740ee87230e4a1f140a28ddf1b72006c7f084bd0a3e009417a4011802207cc0088005003a03cc00680b70202001c0e18015013a02940188091020a05640a4858d207a168c05d84f9008100c600e80b7006200e404a8033015100e625381c30362)) (q (ReplayFast.packedGroup 3 0x8c2e38d608003004c0038001000a0414007808f0055003e006812500220014000800b003a05b4003810500be00546b38d69014a003c02a81031aba358401b823080270004002800d024a0114008800b000e04141f980150cb6028c30780e503e60082006c0110002002c0038105000a00341f98015014a028c08180e5006e00240f983cf00e20082006c0110002002c00685430aa6004c00b81f302f5005e06081f302d2316a009c0110002002c00e816d0182001c08280e5005e3f140fb819a801b003400e80010182004c01489811d0e017c0c8400d801a0012008c0010182001403f8061001b0f6c0154001804a) (ReplayFast.packedGroup 2 0xe80010156001c000800b00060a440048177000a0bec3928ddf1b7215c47cb8dbd1b9e050404e80db0bb23f0c030805f093e02d41e78fc1003100260058034800f007c000c0010aba003408c8125000a002c00e816d000e0d3c02f84310012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25060 : (runProg 6 (evenMask 217) (s25060,get4 s25060 0) p25060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h60 h64 h72 h76 h79 h80 h84 h88 h103 h108 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4334,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1286 93),(R Z5535 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2048 8),Z6584,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2992⟩,⟨⟨(R u8 Z147 8),(R (R Z4534 u96 96) u112 112),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1418,(R Z5667 u112 112),Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3229⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4708 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5788,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z7307,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3536⟩,⟨⟨Z988,(R Z5417 u84 84),Z988,Z988⟩,⟨Z1845,Z6120,Z1845,Z1845⟩,⟨Z2770,(R Z7769 u108 108),Z2770,Z2770⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4414,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1332,(R Z5569 u60 60),Z1332,Z1332⟩,⟨Z2151,(R Z6644 u108 108),Z2151,Z2151⟩,Z3026⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4568,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u29 Z1477 29),(R Z5701 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6990,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3322⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5326 u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1749,Z5841,Z1749,Z1749⟩,⟨(R u49 Z2579 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩,⟨⟨Z1065,Z5445,Z1065,Z1065⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6216,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u39 Z2806 39),(R (R (R Z7831 u64 64) u108 108) u128 128),(R u39 Z2806 39),(R u39 Z2806 39)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4452 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1356,(R Z5601 u96 96),Z1356,Z1356⟩,⟨Z2197,Z6714,Z2197,Z2197⟩,Z3047⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4651,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5735 u60 60) u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7065,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5361 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z1783 39),Z5956,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2617 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩,⟨⟨(R u88 Z1124 88),(R Z5476 u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1956,Z6408,Z1956,Z1956⟩,(R u120 Z2878 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4507,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1394,Z5637,Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z6837,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u14 Z478 14),(R Z4683 u60 60),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1564 29),Z5759,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z7128,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩,⟨⟨(R Z932 u84 84),(R Z5383 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1824,(R (R Z6028 u64 64) u128 128),Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z7697,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩,⟨⟨(R u88 Z1175 88),(R Z5510 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z1984 39),Z6524,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2970 u60 60),(R Z4278 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4352 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1304,(R Z5540 u96 96),Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z6599 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2996⟩,⟨⟨(R u76 Z176 76),(R (R Z4544 u60 60) u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u76 Z1442 76),(R Z5677 u60 60),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2319 109),(R Z6910 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z550 79),(R Z4728 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5801,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z7324,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3564⟩,⟨⟨Z997,Z5425,Z997,Z997⟩,⟨Z1851,Z6148,Z1851,Z1851⟩,⟨(R u120 Z2774 120),(R (R (R Z7781 u64 64) u108 108) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4426 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1342,(R Z5574 u60 60),Z1342,Z1342⟩,⟨Z2158,Z6660,Z2158,Z2158⟩,Z3031⟩,⟨⟨(R u14 Z267 14),Z4584,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1486 93),(R Z5711 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨(R u14 Z688 14),(R Z5339 u84 84),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1753,(R Z5850 u60 60),Z1753,Z1753⟩,⟨(R u49 Z2589 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3617⟩,⟨⟨(R u93 Z1082 93),(R Z5455 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R (R Z6232 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2817 120),Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,(R Z5606 u96 96),Z1360,Z1360⟩,⟨Z2210,(R (R Z6778 u64 64) u128 128),Z2210,Z2210⟩,Z3051⟩,⟨⟨(R u8 Z366 8),(R Z4655 u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1507 29),(R (R Z5740 u60 60) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7097,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3413⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5367 u84 84) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1811,Z5980,Z1811,Z1811⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7587 u64 64) u128 128),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3671⟩,⟨⟨(R u88 Z1135 88),(R Z5489 u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1963,Z6428,Z1963,Z1963⟩,(R (R u120 Z2887 120) u128 128),Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4516 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1402,(R Z5646 u112 112),Z1402,Z1402⟩,⟨Z2247,(R Z6849 u108 108),Z2247,Z2247⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z495,Z4688,Z495,Z495⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5771 u60 60),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2515 113),Z7140,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩,⟨⟨Z941,(R Z5389 u84 84),Z941,Z941⟩,⟨Z1828,Z6060,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z7706,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3729⟩,⟨⟨(R u88 Z1181 88),(R Z5518 u60 60),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z1996 39),Z6536,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2978,(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4367,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1317,Z5549,Z1317,Z1317⟩,⟨(R u109 Z2116 109),Z6612,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3011⟩,⟨⟨(R u1 Z200 1),(R Z4549 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5690 u60 60),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2325 109),Z6949,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u79 Z557 79),(R Z5314 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1723,(R (R Z5808 u60 60) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7328,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3577⟩,⟨⟨Z1004,Z5430,Z1004,Z1004⟩,⟨Z1860,Z6172,Z1860,Z1860⟩,⟨Z2778,(R Z7799 u108 108),Z2778,Z2778⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4435,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1347,(R Z5580 u112 112),Z1347,Z1347⟩,⟨Z2182,Z6676,Z2182,Z2182⟩,Z3035⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4602 u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1492 93),(R Z5716 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z7054,Z2382,Z2382⟩,Z3339⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5345 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1759,(R Z5855 u112 112),Z1759,Z1759⟩,⟨(R u113 Z2603 113),Z7519,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩,⟨⟨Z1095,(R (R Z5461 u60 60) u96 96),Z1095,Z1095⟩,⟨Z1936,Z6260,Z1936,Z1936⟩,Z2828,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4486,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1370,Z5615,Z1370,Z1370⟩,⟨Z2230,Z6800,Z2230,Z2230⟩,Z3093⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4664 u60 60),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u93 Z1531 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z7101,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩,⟨⟨Z883,(R (R Z5372 u84 84) u96 96),Z883,Z883⟩,⟨Z1815,Z6000,Z1815,Z1815⟩,⟨(R (R Z2654 u56 56) u60 60),Z7606,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3682⟩,⟨⟨Z1148,Z5498,Z1148,Z1148⟩,⟨Z1971,Z6444,Z1971,Z1971⟩,(R u113 Z2933 113),Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4525 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1408,(R Z5654 u96 96),Z1408,Z1408⟩,⟨(R (R Z2268 u12 12) u60 60),Z6857,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3183⟩,⟨⟨Z505,(R (R Z4699 u60 60) u112 112),Z505,Z505⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5776 u60 60),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2522,(R (R Z7151 u64 64) u128 128),Z2522,Z2522⟩,Z3512⟩,⟨⟨Z960,(R Z5402 u84 84),Z960,Z960⟩,⟨Z1832,(R Z6075 u108 108),Z1832,Z1832⟩,⟨Z2752,(R (R Z7722 u64 64) u128 128),Z2752,Z2752⟩,Z3738⟩,⟨⟨Z1200,Z5522,Z1200,Z1200⟩,⟨(R u39 Z2003 39),Z6556,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2984,(R Z4308 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4401 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,(R Z5556 u60 60),Z1327,Z1327⟩,⟨Z2136,(R (R Z6628 u64 64) u128 128),Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u65 Z233 65),Z4555,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1472 29),(R Z5695 u60 60),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6983,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5320 u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1734,(R Z5815 u60 60),Z1734,Z1734⟩,⟨Z2575,(R (R Z7352 u64 64) u128 128),Z2575,Z2575⟩,Z3585⟩,⟨⟨(R Z1014 u24 24),(R Z5440 u60 60),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1869 u108 108),Z6200,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z7817 u64 64) u128 128),Z2787,Z2787⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1352,(R Z5587 u96 96),Z1352,Z1352⟩,⟨(R Z2186 u108 108),Z6696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3043⟩,⟨⟨(R u39 (R u8 Z307 8) 39),(R Z4612 u60 60),(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5722 u60 60) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7060,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3355⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z5353 u84 84),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1763,Z5862,Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3639⟩,⟨⟨(R Z1118 u24 24),Z5466,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1946,Z6284,Z1946,Z1946⟩,(R u120 (R u88 Z2870 88) 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4494 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1383,(R Z5622 u60 60),Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z6812,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z455 u77 77),Z4671,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1553,(R Z5752 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3455⟩,⟨⟨Z926,(R (R Z5377 u84 84) u112 112),Z926,Z926⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,⟨(R u120 Z2665 120),(R (R Z7622 u64 64) u128 128),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3708⟩,⟨⟨(R Z1170 u24 24),(R Z5506 u60 60),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,(R Z6508 u108 108),Z1975,Z1975⟩,Z2946,(R Z4267 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4530 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,(R (R Z5660 u60 60) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z536 u12 12),(R Z4704 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5781 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7264 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3525⟩,⟨⟨(R Z983 u84 84),(R (R Z5410 u84 84) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1836,Z6092,Z1836,Z1836⟩,⟨(R u120 Z2763 120),(R (R Z7740 u64 64) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3759⟩,⟨⟨(R u29 Z1255 29),Z5530,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z6568 u64 64) u128 128),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2988,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4347,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1287 93),(R Z5536 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2068 120),Z6588,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2993⟩,⟨⟨(R u8 Z148 8),(R (R Z4535 u96 96) u112 112),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1424,(R Z5669 u60 60),Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z6903,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4722 u60 60),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5797 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z7309,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3538⟩,⟨⟨Z991,Z5418,Z991,Z991⟩,⟨Z1847,Z6128,Z1847,Z1847⟩,⟨(R u120 Z2771 120),Z7770,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4418,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1335,Z5570,Z1335,Z1335⟩,⟨Z2152,(R Z6648 u108 108),Z2152,Z2152⟩,Z3028⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z4572 u112 112),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5705 u60 60),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2337 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3323⟩,⟨⟨(R u76 Z605 76),(R (R Z5329 u84 84) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1750,(R (R Z5844 u60 60) u112 112),Z1750,Z1750⟩,⟨(R u49 Z2586 49),(R (R (R Z7382 u64 64) u108 108) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3614⟩,⟨⟨(R u93 Z1070 93),(R Z5449 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6220,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2807 39),(R (R (R Z7832 u64 64) u108 108) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4458 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1357,(R Z5602 u96 96),Z1357,Z1357⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,Z3048⟩,⟨⟨(R u8 Z354 8),Z4652,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1504 29),(R Z5736 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7066,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5363 u84 84) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,Z5960,Z1789,Z1789⟩,⟨Z2628,Z7580,Z2628,Z2628⟩,Z3649⟩,⟨⟨(R u88 Z1132 88),(R Z5478 u60 60),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1957,Z6412,Z1957,Z1957⟩,(R u120 (R u88 Z2879 88) 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4508,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1395,(R Z5638 u112 112),Z1395,Z1395⟩,⟨Z2241,(R (R Z6838 u64 64) u128 128),Z2241,Z2241⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z483 u12 12),(R Z4684 u60 60),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1566 29),Z5760,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z7137,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨(R Z933 u84 84),(R (R Z5385 u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1825,Z6032,Z1825,Z1825⟩,⟨(R u49 Z2687 49),(R Z7698 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3722⟩,⟨⟨(R u88 Z1177 88),Z5512,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u39 Z1987 39),Z6527,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2973,(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4362,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z5541 u96 96),Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2997⟩,⟨⟨(R u76 Z182 76),(R Z4546 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1443,Z5678,Z1443,Z1443⟩,⟨(R u109 Z2320 109),Z6911,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩,⟨⟨(R u79 Z551 79),Z4730,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5802 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7325 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3566⟩,⟨⟨Z998,(R Z5426 u112 112),Z998,Z998⟩,⟨Z1854,Z6152,Z1854,Z1854⟩,⟨(R u120 Z2775 120),(R (R Z7786 u64 64) u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3793⟩⟩,⟨⟨⟨Z35,Z4430,Z35,Z35⟩,⟨Z1343,Z5576,Z1343,Z1343⟩,⟨Z2159,Z6664,Z2159,Z2159⟩,Z3032⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4596,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1488 93),(R (R Z5712 u96 96) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),Z7037,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3331⟩,⟨⟨(R u14 Z689 14),(R (R Z5341 u84 84) u96 96),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1755,(R Z5851 u60 60),Z1755,Z1755⟩,⟨(R u49 Z2590 49),Z7513,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3618⟩,⟨⟨(R u93 Z1083 93),(R Z5457 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,(R u120 Z2818 120),Z3853⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4470 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1367,(R Z5607 u96 96),Z1367,Z1367⟩,⟨Z2211,Z6793,Z2211,Z2211⟩,Z3080⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4656 u112 112),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5741 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7098,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),Z5988,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2651 u56 56),Z7597,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3672⟩,⟨⟨(R u88 Z1137 88),(R Z5491 u60 60),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1967,Z6432,Z1967,Z1967⟩,(R u49 Z2895 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4518 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,(R Z5650 u60 60),Z1403,Z1403⟩,⟨Z2253,Z6850,Z2253,Z2253⟩,Z3158⟩,⟨⟨(R u76 Z499 76),Z4691,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1592 93),Z5772,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z7141,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩,⟨⟨Z944,(R Z5397 u84 84),Z944,Z944⟩,⟨Z1829,Z6064,Z1829,Z1829⟩,⟨(R u113 Z2720 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩,⟨⟨(R u88 Z1184 88),Z5519,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1999 39),(R Z6544 u108 108),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2979,(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1321,Z5550,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6616,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3012⟩,⟨⟨(R Z218 u13 13),(R Z4550 u96 96),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1468 29),Z5691,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6956,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5315 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1729,(R Z5809 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z7329,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩,⟨⟨Z1005,(R Z5432 u96 96),Z1005,Z1005⟩,⟨(R Z1865 u108 108),Z6184,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2779,(R (R (R Z7802 u64 64) u108 108) u128 128),Z2779,Z2779⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1348,(R Z5584 u60 60),Z1348,Z1348⟩,⟨(R Z2183 u108 108),Z6680,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3037⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4603 u112 112),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1493 93),(R Z5718 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z7055,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3341⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5347 u84 84) u112 112),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1760,(R Z5856 u112 112),Z1760,Z1760⟩,⟨(R u113 Z2604 113),Z7520,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨Z1102,(R Z5462 u96 96),Z1102,Z1102⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,Z2831,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4487,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1380,Z5616,Z1380,Z1380⟩,⟨Z2232,(R (R Z6805 u64 64) u128 128),Z2232,Z2232⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4666,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1533 93),(R (R Z5746 u96 96) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),Z7102,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩,⟨⟨Z894,(R Z5373 u84 84),Z894,Z894⟩,⟨(R Z1817 u103 103),(R Z6004 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2659 120),(R (R Z7611 u64 64) u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3684⟩,⟨⟨Z1161,(R (R Z5500 u60 60) u112 112),Z1161,Z1161⟩,⟨Z1972,(R (R Z6448 u64 64) u128 128),Z1972,Z1972⟩,(R u113 Z2934 113),(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4526 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R Z5656 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2297 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3202⟩,⟨⟨(R Z510 u78 78),(R (R Z4700 u60 60) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5777,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2523 49),Z7175,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3514⟩,⟨⟨Z979,(R (R Z5403 u84 84) u112 112),Z979,Z979⟩,⟨Z1833,(R Z6076 u108 108),Z1833,Z1833⟩,⟨Z2754,(R (R Z7726 u64 64) u128 128),Z2754,Z2754⟩,Z3741⟩,⟨⟨(R u120 (R u88 Z1231 88) 120),Z5526,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2030,Z6560,Z2030,Z2030⟩,Z2985,(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4402 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1328,Z5557,Z1328,Z1328⟩,⟨Z2140,(R Z6632 u108 108),Z2140,Z2140⟩,Z3019⟩,⟨⟨(R Z244 u77 77),Z4556,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1473 29),Z5696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6984,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5322 u84 84) u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z7353,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩,⟨⟨(R Z1015 u24 24),Z5441,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1870 u108 108),Z6204,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2801 39),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4449 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1353,(R Z5593 u112 112),Z1353,Z1353⟩,⟨Z2187,(R (R Z6700 u64 64) u128 128),Z2187,Z2187⟩,Z3044⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4615,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1500,(R Z5724 u96 96),Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z7061 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3357⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z5357 u84 84),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1765,(R (R Z5866 u60 60) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3641⟩,⟨⟨(R Z1119 u24 24),(R Z5468 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,(R u120 Z2872 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4495 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1384,Z5624,Z1384,Z1384⟩,⟨(R Z2237 u108 108),(R (R Z6817 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z459,Z4672,Z459,Z459⟩,⟨(R u29 Z1554 29),Z5754,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z7119,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3456⟩,⟨⟨Z927,(R (R Z5379 u60 60) u84 84),Z927,Z927⟩,⟨Z1821,Z6020,Z1821,Z1821⟩,⟨(R u120 Z2666 120),Z7688,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3710⟩,⟨⟨(R Z1171 u24 24),(R Z5507 u60 60),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1976,Z6512,Z1976,Z1976⟩,Z2953,(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4531 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R Z5661 u96 96),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4705 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5782 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7265 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3528⟩,⟨⟨(R Z984 u84 84),(R (R Z5411 u84 84) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1837,Z6096,Z1837,Z1837⟩,⟨(R u120 Z2764 120),(R (R Z7747 u64 64) u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3761⟩,⟨⟨(R u29 Z1266 29),Z5531,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6572,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z2989,(R Z4326 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4350 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1292 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6592,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z2994⟩,⟨⟨(R u8 Z160 8),(R (R Z4536 u96 96) u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5673,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2316 109),Z6906,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z546 76),(R Z4724 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5799 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z7322,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩,⟨⟨Z992,(R Z5420 u96 96),Z992,Z992⟩,⟨Z1848,Z6132,Z1848,Z1848⟩,⟨(R u120 Z2772 120),(R (R Z7775 u64 64) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4419,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1337,Z5571,Z1337,Z1337⟩,⟨Z2156,(R (R (R Z6652 u64 64) u108 108) u128 128),Z2156,Z2156⟩,Z3029⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R Z4579 u60 60),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u93 Z1484 93),(R Z5708 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6994 u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3324⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5335 u84 84) u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1751,(R Z5845 u112 112),Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z7490,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3615⟩,⟨⟨(R u93 Z1076 93),(R Z5451 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6224,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2809 u56 56),(R (R Z7842 u64 64) u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4462,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,(R (R Z5603 u96 96) u112 112),Z1358,Z1358⟩,⟨Z2199,Z6723,Z2199,Z2199⟩,Z3049⟩,⟨⟨(R u8 Z357 8),(R Z4653 u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1505 29),(R Z5737 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),Z7086,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5364 u84 84) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1799,Z5964,Z1799,Z1799⟩,⟨Z2644,Z7582,Z2644,Z2644⟩,Z3651⟩,⟨⟨(R u88 Z1133 88),Z5479,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1961,Z6416,Z1961,Z1961⟩,(R u120 (R u88 Z2882 88) 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4511,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1396,(R (R Z5644 u60 60) u112 112),Z1396,Z1396⟩,⟨Z2243,(R (R Z6847 u64 64) u128 128),Z2243,Z2243⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z488 76),Z4686,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1568 29),Z5768,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R Z7138 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨Z934,(R (R Z5387 u60 60) u84 84),Z934,Z934⟩,⟨Z1826,Z6036,Z1826,Z1826⟩,⟨(R u49 Z2688 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3725⟩,⟨⟨(R u88 Z1179 88),Z5514,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z1989 39),Z6528,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2975,(R Z4286 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4365,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1309,Z5542,Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R Z6604 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2998⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4547 u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u76 Z1449 76),Z5679,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2322 109),Z6924,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u79 Z555 79),Z4731,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5804 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z7326,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3572⟩,⟨⟨Z999,(R Z5428 u60 60),Z999,Z999⟩,⟨Z1856,Z6160,Z1856,Z1856⟩,⟨(R u120 Z2776 120),(R (R Z7795 u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1344,(R (R Z5578 u60 60) u112 112),Z1344,Z1344⟩,⟨Z2171,Z6668,Z2171,Z2171⟩,Z3033⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4599,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z5714 u60 60) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z7040,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3335⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5342 u84 84),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1756,Z5852,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z7515 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩,⟨⟨(R u93 Z1088 93),(R Z5458 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1931,Z6252,Z1931,Z1931⟩,(R u120 Z2820 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4474,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1368,(R Z5612 u112 112),Z1368,Z1368⟩,⟨Z2215,Z6795,Z2215,Z2215⟩,Z3082⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4662 u60 60),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u29 Z1509 29),(R Z5742 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7099,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3422⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5370 u60 60) u84 84) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),Z5992,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2652 u60 60),(R (R Z7604 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3675⟩,⟨⟨Z1140,Z5493,Z1140,Z1140⟩,⟨Z1968,Z6436,Z1968,Z1968⟩,(R u113 Z2921 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4519 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1406,(R Z5651 u60 60),Z1406,Z1406⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6855 u64 64) u128 128),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z500 76),Z4692,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5773,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2519 113),Z7143,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩,⟨⟨Z953,(R (R Z5398 u84 84) u112 112),Z953,Z953⟩,⟨Z1830,Z6068,Z1830,Z1830⟩,⟨Z2731,(R (R (R Z7717 u64 64) u108 108) u128 128),Z2731,Z2731⟩,Z3735⟩,⟨⟨Z1190,Z5520,Z1190,Z1190⟩,⟨(R u39 Z2001 39),Z6548,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2982,(R (R Z4294 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4378 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,Z5552,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6620,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3015⟩,⟨⟨(R u65 Z221 65),(R Z4551 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1469 29),Z5692,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6960,Z2329,Z2329⟩,Z3263⟩,⟨⟨(R u76 Z593 76),(R (R Z5316 u84 84) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1730,(R Z5810 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2558 113),Z7330,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩,⟨⟨Z1009,Z5434,Z1009,Z1009⟩,⟨(R Z1866 u108 108),Z6192,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2780,(R (R Z7807 u64 64) u128 128),Z2780,Z2780⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4443,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1350,(R Z5585 u60 60),Z1350,Z1350⟩,⟨(R Z2184 u108 108),(R (R Z6688 u64 64) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3038⟩,⟨⟨Z300,(R Z4604 u112 112),Z300,Z300⟩,⟨(R u93 Z1495 93),(R Z5719 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7058,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3351⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5349 u60 60) u84 84),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1761,(R Z5860 u60 60),Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨Z1114,(R Z5463 u96 96),Z1114,Z1114⟩,⟨Z1940,Z6276,Z1940,Z1940⟩,(R Z2839 u103 103),Z3868⟩⟩,⟨⟨⟨Z87,Z4491,Z87,Z87⟩,⟨Z1381,Z5618,Z1381,Z1381⟩,⟨Z2233,Z6807,Z2233,Z2233⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4667,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),(R (R Z5750 u60 60) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),Z7103,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3452⟩,⟨⟨Z906,(R Z5375 u84 84),Z906,Z906⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R u120 Z2660 120),(R (R (R Z7617 u64 64) u108 108) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3688⟩,⟨⟨Z1167,(R Z5501 u112 112),Z1167,Z1167⟩,⟨Z1973,Z6496,Z1973,Z1973⟩,(R u113 Z2939 113),(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4527 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1410,(R Z5657 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z6863 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z512,(R Z4702 u112 112),Z512,Z512⟩,⟨(R (R Z1628 u24 24) u64 64),Z5778,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z7219,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨Z980,(R (R Z5405 u60 60) u84 84),Z980,Z980⟩,⟨Z1834,Z6080,Z1834,Z1834⟩,⟨(R Z2757 u56 56),(R (R Z7729 u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3756⟩,⟨⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R Z5527 u112 112),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨(R u39 Z2032 39),Z6564,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2986,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4404 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1329,Z5558,Z1329,Z1329⟩,⟨Z2145,(R Z6636 u108 108),Z2145,Z2145⟩,(R Z3020 u60 60)⟩,⟨⟨Z247,Z4564,Z247,Z247⟩,⟨(R u29 Z1474 29),(R (R Z5699 u60 60) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6986,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3320⟩,⟨⟨(R u76 Z599 76),(R (R Z5324 u60 60) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1736,(R Z5838 u112 112),Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z7362,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3591⟩,⟨⟨Z1042,Z5442,Z1042,Z1042⟩,⟨Z1871,(R Z6208 u108 108),Z1871,Z1871⟩,⟨(R u39 Z2803 39),(R (R (R Z7826 u64 64) u108 108) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4450 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1354,(R Z5595 u60 60),Z1354,Z1354⟩,⟨(R Z2188 u108 108),(R (R Z6708 u64 64) u128 128),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3045⟩,⟨⟨(R u79 Z340 79),Z4619,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1501 29),(R Z5732 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7062,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3359⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5358 u84 84) u112 112),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u39 Z1770 39),(R (R Z5867 u60 60) u112 112),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2615 113),(R (R (R Z7551 u64 64) u108 108) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩,⟨⟨(R Z1121 u24 24),Z5472,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1949,(R (R Z6292 u64 64) u128 128),Z1949,Z1949⟩,(R u120 (R u88 Z2873 88) 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4496 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1389,(R Z5633 u112 112),Z1389,Z1389⟩,⟨(R Z2238 u108 108),Z6831,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u14 Z465 14),(R Z4673 u112 112),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1555 29),(R Z5756 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z7120,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩,⟨⟨(R Z930 u84 84),(R Z5380 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1822,Z6024,Z1822,Z1822⟩,⟨(R u120 Z2671 120),Z7689,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3715⟩,⟨⟨(R Z1172 u24 24),Z5508,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1980 39),Z6516,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z2964,(R Z4274 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z4532 u96 96),Z139,Z139⟩,⟨Z1414,(R Z5662 u96 96),Z1414,Z1414⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3209⟩,⟨⟨(R u76 Z542 76),(R Z4706 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5786 u60 60),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3531⟩,⟨⟨(R Z985 u84 84),(R (R Z5415 u60 60) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1838,(R (R Z6100 u64 64) u128 128),Z1838,Z1838⟩,⟨Z2768,(R (R (R Z7753 u64 64) u108 108) u128 128),Z2768,Z2768⟩,Z3762⟩,⟨⟨(R u29 Z1267 29),(R Z5532 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2043 8),(R Z6576 u108 108),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2990,(R Z4328 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4351 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1293 93),(R (R Z5539 u60 60) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6596,Z2083,Z2083⟩,Z2995⟩,⟨⟨(R Z165 u12 12),(R (R Z4542 u60 60) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5675 u112 112),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2318 109),Z6909,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z548 76),(R Z4727 u60 60),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5800,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z7323,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3543⟩,⟨⟨Z993,Z5424,Z993,Z993⟩,⟨Z1850,Z6136,Z1850,Z1850⟩,⟨(R u120 Z2773 120),(R Z7776 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5572 u112 112),Z1341,Z1341⟩,⟨Z2157,Z6656,Z2157,Z2157⟩,Z3030⟩,⟨⟨(R u8 Z263 8),Z4583,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1485 93),(R Z5710 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7008 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3325⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5337 u60 60) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1752,(R Z5846 u112 112),Z1752,Z1752⟩,⟨(R u49 Z2588 49),Z7495,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3616⟩,⟨⟨(R u93 Z1077 93),(R Z5454 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z6228,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2815 120),(R (R Z7848 u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,(R (R Z5605 u60 60) u96 96),Z1359,Z1359⟩,⟨Z2209,Z6737,Z2209,Z2209⟩,Z3050⟩,⟨⟨(R u8 Z360 8),(R Z4654 u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5738 u96 96) u112 112),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2457 u16 16),(R (R Z7094 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5366 u84 84) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1801,Z5968,Z1801,Z1801⟩,⟨(R (R Z2649 u56 56) u60 60),Z7585,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3656⟩,⟨⟨(R u88 Z1134 88),Z5480,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,Z6420,Z1962,Z1962⟩,(R u120 (R u88 Z2885 88) 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4514 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1400,(R Z5645 u112 112),Z1400,Z1400⟩,⟨Z2244,Z6848,Z2244,Z2244⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z489 76),Z4687,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1590 93),(R Z5769 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7139,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩,⟨⟨Z936,(R Z5388 u84 84),Z936,Z936⟩,⟨Z1827,Z6052,Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R Z7705 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3726⟩,⟨⟨(R u88 Z1180 88),(R Z5516 u112 112),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z1993 39),(R (R Z6532 u64 64) u128 128),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2976,(R Z4287 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4366,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1315,(R Z5546 u112 112),Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z6608,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999⟩,⟨⟨(R u1 Z195 1),(R Z4548 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z1455 76),(R Z5688 u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2323 109),Z6948,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u79 Z556 79),Z4732,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7327,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩,⟨⟨Z1003,Z5429,Z1003,Z1003⟩,⟨Z1857,(R (R Z6168 u64 64) u128 128),Z1857,Z1857⟩,⟨Z2777,(R Z7797 u108 108),Z2777,Z2777⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4434,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1346,(R Z5579 u112 112),Z1346,Z1346⟩,⟨Z2180,(R (R Z6672 u64 64) u128 128),Z2180,Z2180⟩,Z3034⟩,⟨⟨(R Z296 u72 72),Z4600,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1490 93),(R Z5715 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7044,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3337⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5343 u84 84),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1757,(R (R Z5854 u60 60) u112 112),Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z7516,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨Z1091,(R (R Z5459 u96 96) u112 112),Z1091,Z1091⟩,⟨Z1934,Z6256,Z1934,Z1934⟩,(R u120 Z2822 120),Z3855⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4479,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1369,(R Z5614 u60 60),Z1369,Z1369⟩,⟨Z2229,Z6797,Z2229,Z2229⟩,Z3087⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4663 u60 60),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7100 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3424⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5371 u84 84) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z5996,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7605 u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3680⟩,⟨⟨Z1146,(R Z5494 u112 112),Z1146,Z1146⟩,⟨Z1969,Z6440,Z1969,Z1969⟩,(R u113 Z2927 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4520 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1407,Z5652,Z1407,Z1407⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6856 u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z501 76),(R (R Z4698 u60 60) u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1594 93),(R Z5774 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩,⟨⟨Z959,(R (R Z5400 u60 60) u84 84),Z959,Z959⟩,⟨Z1831,Z6072,Z1831,Z1831⟩,⟨Z2734,Z7720,Z2734,Z2734⟩,Z3737⟩,⟨⟨Z1193,(R Z5521 u96 96),Z1193,Z1193⟩,⟨(R u39 Z2002 39),Z6552,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2983,(R (R Z4296 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4380 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1323,(R Z5554 u112 112),Z1323,Z1323⟩,⟨Z2133,Z6624,Z2133,Z2133⟩,Z3016⟩,⟨⟨(R u65 Z232 65),(R Z4552 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1470 29),(R Z5693 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6963,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨(R u76 Z594 76),(R Z5317 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1733,(R Z5814 u60 60),Z1733,Z1733⟩,⟨Z2574,(R (R Z7331 u64 64) u128 128),Z2574,Z2574⟩,Z3582⟩,⟨⟨(R Z1010 u24 24),(R Z5438 u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1868 u108 108),Z6196,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2785,(R (R Z7816 u64 64) u128 128),Z2785,Z2785⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1351,Z5586,Z1351,Z1351⟩,⟨(R Z2185 u108 108),Z6692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3042⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z4611 u60 60),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R u93 Z1497 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z7059,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3352⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5350 u84 84),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1762,(R Z5861 u60 60),Z1762,Z1762⟩,⟨(R u113 Z2612 113),Z7533,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3637⟩,⟨⟨(R Z1116 u24 24),Z5464,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,(R u120 Z2867 120),Z3873⟩⟩,⟨⟨⟨Z88,(R Z4493 u112 112),Z88,Z88⟩,⟨Z1382,(R Z5620 u112 112),Z1382,Z1382⟩,⟨Z2235,Z6810,Z2235,Z2235⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5751 u60 60) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2505 49),Z7105,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3454⟩,⟨⟨Z907,(R Z5376 u84 84),Z907,Z907⟩,⟨Z1819,Z6012,Z1819,Z1819⟩,⟨Z2662,Z7620,Z2662,Z2662⟩,Z3707⟩,⟨⟨(R Z1169 u24 24),(R Z5502 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,Z6500,Z1974,Z1974⟩,Z2942,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4528 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,(R (R Z5658 u96 96) u112 112),Z1411,Z1411⟩,⟨(R u45 Z2300 45),(R (R (R Z6868 u64 64) u108 108) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4703 u112 112),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5780 u60 60) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3521⟩,⟨⟨Z981,(R (R (R Z5409 u60 60) u84 84) u112 112),Z981,Z981⟩,⟨Z1835,Z6084,Z1835,Z1835⟩,⟨(R u120 Z2762 120),(R (R Z7731 u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3758⟩,⟨⟨Z1254,(R Z5529 u60 60),Z1254,Z1254⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z6567 u64 64) u128 128),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2987,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4410 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1330,(R Z5567 u112 112),Z1330,Z1330⟩,⟨Z2150,(R Z6640 u108 108),Z2150,Z2150⟩,(R Z3023 u60 60)⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4566,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u29 Z1476 29),(R Z5700 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),Z6988,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5325 u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1737,(R Z5840 u60 60),Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3595⟩,⟨⟨(R u29 Z1044 29),(R Z5443 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6212,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2804 39),(R (R (R Z7829 u64 64) u108 108) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4451 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1355,(R Z5598 u96 96),Z1355,Z1355⟩,⟨Z2189,(R (R Z6712 u64 64) u128 128),Z2189,Z2189⟩,Z3046⟩,⟨⟨(R u79 Z343 79),Z4620,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1502 29),(R (R Z5733 u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z7064,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3361⟩,⟨⟨Z830,(R (R Z5360 u60 60) u84 84),Z830,Z830⟩,⟨(R u39 Z1782 39),(R Z5868 u112 112),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2616 113),Z7554,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩,⟨⟨(R u88 Z1122 88),Z5475,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1951,(R (R Z6400 u64 64) u128 128),Z1951,Z1951⟩,(R u120 (R u88 Z2876 88) 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4506,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1392,(R Z5635 u60 60),Z1392,Z1392⟩,⟨(R Z2239 u108 108),Z6833,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u14 Z476 14),(R Z4675 u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1557 29),(R Z5758 u60 60),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩,⟨⟨(R Z931 u84 84),(R Z5381 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1823,(R (R Z6027 u64 64) u128 128),Z1823,Z1823⟩,⟨(R Z2678 u84 84),(R (R Z7696 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3716⟩,⟨⟨(R Z1173 u24 24),Z5509,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1983 39),Z6520,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2965,(R Z4276 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4533 u96 96) u112 112),Z141,Z141⟩,⟨Z1415,Z5666,Z1415,Z1415⟩,⟨(R u109 Z2313 109),Z6890,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4707 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5787 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R (R Z7277 u64 64) u108 108) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3533⟩,⟨⟨(R Z986 u84 84),(R (R Z5416 u60 60) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1840,Z6108,Z1840,Z1840⟩,⟨Z2769,(R (R Z7758 u64 64) u128 128),Z2769,Z2769⟩,Z3763⟩,⟨⟨(R u93 Z1281 93),(R Z5533 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2045 8),Z6580,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2991,Z4332⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25060 ok25060)
