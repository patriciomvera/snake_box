import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s33948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 1288081174635470862) (lf 1008923977362178134) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028284) (lf 7084369478396991160372) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 13154844740) (lf 1876163) (lf 1876163))) (node (node (lf 40134926016521) (lf 3408241) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234443) (lf 1008885487811280912) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 10403037198) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 1071957877524906022) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 1008889885857439768) (lf 43432789794823) (lf 43432789794823)) (node (lf 105564995960976) (lf 810734797835272222) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912656949392) (lf 1044953871208480856) (lf 114912656949392) (lf 114912656949392)) (lf 7986798679)) (node (node (lf 47830836387863) (lf 1008901980485435427) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 918844280247222312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 140749300678670) (lf 15101272279) (lf 15101272279)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7379409277394614468624) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8265105214304626065460) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 17181474884) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 900803493189976088) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 13154607172) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 1044953872617767000) (lf 15906726093) (lf 15906726093))) (node (node (lf 783713206245908614) (lf 918823944785068062) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400341) (lf 127552476479496) (lf 16443400341) (lf 16443400341)) (lf 206716105818200)) (node (node (lf 118207768879239) (lf 864791188308672547) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007679) (lf 7527082324569524437036) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 140749837598740) (lf 680011) (lf 680011)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 8264916043329066860560) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758931077) (lf 7896107289032050409536) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 17181638744) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167489035) (lf 864780748316999696) (lf 5167489035) (lf 5167489035)) (node (lf 61026049810447) (lf 7084333434206809341976) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 2097307) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 1044949476047650886) (lf 16040911023) (lf 16040911023))) (node (node (lf 792713258540826760) (lf 105564055535656) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 6936804533563976614036) (lf 8264961087021922041886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 140749837500424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249001663)) (node (node (lf 48929945346069) (lf 918841539252813888) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 8265042159511796252716) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 1153052356557783062) (lf 6510338127) (lf 6510338127)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 7379517363785671557136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 8265105227498765598796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 972874287541846052) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 89620398538776) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971407) (lf 7896026202248525037592) (lf 131403384971407) (lf 131403384971407)) (node (lf 936861435992506508) (lf 891820488761327684) (lf 936861435992506508) (lf 936861435992506508)) (lf 16309182643)) (node (node (lf 3556974613) (lf 878307491996762156) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669491) (lf 819749693805658152) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 1107982274752593932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3219847)) (node (node (lf 828746454143238280) (lf 1008916280780783688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 819750794927980590) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818520) (lf 118758396592166) (lf 193520556818520) (lf 193520556818520)) (lf 3408175)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 6420151563962208682000) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744817) (lf 7379562419573154644020) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 15570763880) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633859947400709554314) (lf 6420178589958019465240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 1071941932995690510) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 127555698294888) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723237347941498886) (lf 89620801191966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3557187603) (lf 6420241643651337650206) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1108013062084804712) (lf 1728595) (lf 1728595)) (lf 16577880279)) (node (node (lf 47830836371475) (lf 864790088797028387) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 1008918473160097832) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 1153052356020912142) (lf 119311441666201) (lf 119311441666201)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 8264852992934283558928) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663171) (lf 7896071254737473241142) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 135253218738246) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 734170311808974864) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 1008889885857480728) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560226109437932765320) (lf 1704091) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 1044942878038360132) (lf 15906676909) (lf 15906676909))) (node (node (lf 149534722342924) (lf 107212987547678) (lf 149534722342924) (lf 149534722342924)) (node (lf 11363716799950764670996) (lf 6715425577628246376478) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134154915823812) (lf 792723703497785352) (lf 134154915823812) (lf 134154915823812)) (lf 1007723)) (node (node (lf 100615985488007) (lf 100066497511478) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 7084369473998944649260) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 91269531746326) (lf 1827027) (lf 1827027)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 7379481334988652527632) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834058006599) (lf 8265060184905422045248) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986864231) (lf 135255500439656) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217707533) (lf 918823943845543952) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852390) (lf 7895990173451506008088) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249124504285601153036) (lf 1044925283906158628) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 202317522370664) (lf 140751985573976) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 936845489248239752) (lf 112161125400616) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857884217955877012) (lf 7896071241543333707806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1044949471886901256) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140753999085790)) (node (node (lf 1261056275853262868) (lf 107215269249088) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 499765) (lf 963864884029276204) (lf 499765) (lf 499765)) (node (lf 6375989279) (lf 107763145932836) (lf 6375989279) (lf 6375989279)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 7379562399781945344016) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 747682759421771784) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1044936279626416164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 819738699561877528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 864774696573861912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 972885279906660420) (lf 61028197523471) (lf 61028197523471)) (lf 7852564533)) (node (node (lf 10268876947) (lf 1008900885470511148) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 864786790262095912) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 82472901722126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 972878684850651272) (lf 1008918473160097859) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 7527136368864564609070) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 17181229094) (lf 141302345490641) (lf 141302345490641)) (lf 3522863)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 7526956208386795044880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 8265006135112823734324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 16510287990) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3277175) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068316684945203691532) (lf 7379409281792660979736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013061) (lf 738675561106538518) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071986469458493610) (lf 891820490170613828) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96216999387271) (lf 819741998096760862) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 7379472335485979164702) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 90169080578056) (lf 1728659) (lf 1728659)) (lf 16577650871)) (node (node (lf 84022336846697872777953286) (lf 900827139937992756) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565532897432) (lf 6641611587432091074604) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709622395033) (lf 118757188632596) (lf 123709622395033) (lf 123709622395033)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 1008885487810969616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953832472922519257092) (lf 8265042165009354391606) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443580645) (lf 15839395948) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 89619861667856) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 7084324427007554584600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 15570526312) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 135253890367606) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 1008895937332641822) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322573477) (lf 810734799580200990) (lf 134702322573477) (lf 134702322573477)) (node (lf 134154915709076) (lf 7969741112153366380552) (lf 134154915709076) (lf 134154915709076)) (lf 16443613373)) (node (node (lf 6715326495144419672198) (lf 1008906383028650038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564851) (lf 7896026213243641315372) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 118757322850326) (lf 1728667) (lf 1728667)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3359067) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 6715425569931664982032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 918844280381472840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 17181802604) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 963877532305375248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 7527082313574408159256) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 140748495478820) (lf 114912724082829) (lf 114912724082829)) (lf 24696946792)) (node (node (lf 12013707411) (lf 123156241842216) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 8265042151815214858270) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 91268860657676) (lf 122610110881943) (lf 122610110881943)) (lf 135255903944894)) (node (node (lf 101715094462613) (lf 1008911880586788928) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581245) (lf 7084360467899201519662) (lf 1581245) (lf 1581245)) (node (lf 1827031) (lf 130852890460196) (lf 1827031) (lf 1827031)) (lf 3375401))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 1333122667058069512) (lf 8265006115321614434320) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57730333745221) (lf 114359612276744) (lf 57730333745221) (lf 57730333745221)) (node (lf 860233) (lf 8560262117887677497380) (lf 860233) (lf 860233))) (node (node (lf 43431850270727) (lf 900803493190197272) (lf 43431850270727) (lf 43431850270727)) (node (lf 106114751783085) (lf 7896107267041817853976) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879339945998) (lf 1107993268728021060) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16443662517)) (node (node (lf 12147957909) (lf 819750800632234030) (lf 12147957909) (lf 12147957909)) (node (lf 105015642742935) (lf 1008905279020367912) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 107761669537806) (lf 53332287348761) (lf 53332287348761)) (lf 3514795)) (node (node (lf 156134677839884) (lf 117660831105102) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292319) (lf 7527172397661583638574) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 1704112) (lf 140752589668568) (lf 140752589668568)) (lf 3424565)))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 6346391609265000529936) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 7896125296833490157620) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 118760409858116) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856010252) (lf 8264852997332330070040) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502109321) (lf 1441947) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693645) (lf 1107994371796418630) (lf 7315693645) (lf 7315693645))) (node (node (lf 6420178585566483398790) (lf 864777994370547742) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929043885775664726162) (lf 8264916051025648255006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443449555) (lf 107761266884616) (lf 16443449555) (lf 16443449555)) (lf 7986815065)) (node (node (lf 87421443301511) (lf 1008905279020367907) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 7527055302971760164908) (lf 499755) (lf 499755)) (node (lf 761931) (lf 828753600833699860) (lf 761931) (lf 761931)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 7379472327789397770256) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758963909) (lf 1008906378532208694) (lf 13758963909) (lf 13758963909)) (node (lf 15906676933) (lf 2097360) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 810737552788455440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 7895981166252251250712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 16375832692) (lf 15772262603) (lf 15772262603)) (node (lf 7449927727) (lf 140753461772398) (lf 7449927727) (lf 7449927727))) (node (node (lf 114910844559503) (lf 95668450738216) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973625493) (lf 7379517371482252951582) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 882806691161735176) (lf 65426915254295) (lf 65426915254295)) (lf 17181802684)) (node (node (lf 7896026205551489900678) (lf 900825483422752832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 864785691690139692) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 7305649325995941199894) (lf 794717) (lf 794717)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 127005875298439) (lf 810727102998806544) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575462789314) (lf 1008916274136858696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 17181868148) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 711652306357305368) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221927) (lf 7084369463003828371480) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 140748629696550) (lf 114912724033677) (lf 114912724033677)) (lf 16577896691)) (node (node (lf 1220629) (lf 878300894926897196) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 963857187447881758) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 127552744914956) (lf 118211661586583) (lf 118211661586583)) (lf 17248821441)) (node (node (lf 101715094446217) (lf 109964249645128) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 12349390886) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 7181017131) (lf 918813494055895056) (lf 7181017131) (lf 7181017131)) (node (lf 12101532535098123534404) (lf 1098963530357309448) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638249700) (lf 972874287676063782) (lf 15638249700) (lf 15638249700))) (node (node (lf 25840603750411) (lf 83568118751256) (lf 25840603750411) (lf 25840603750411)) (node (lf 864788446912544912) (lf 8265060162915189489688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 1044943975603830854) (lf 114912724066449) (lf 114912724066449)) (lf 16443547829)) (node (node (lf 17044108140563) (lf 900815587817930787) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 918839882200645672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 127552879132686) (lf 6510288969) (lf 6510288969)) (lf 3211529)) (node (node (lf 1302559) (lf 123158389325902) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 8265060175009817395246) (lf 1564831) (lf 1564831)) (node (lf 106994141370981130044981282) (lf 15973351534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408183))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 5829855753602429288464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028284) (lf 7379517383576880857140) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 13289062470) (lf 1876131) (lf 1876131))) (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772000427) (lf 8265105194513416765456) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 9530466318) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176133265261412394) (lf 140749837746214) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 43433863536647) (lf 1008895936929988632) (lf 43433863536647) (lf 43433863536647)) (node (lf 105564995944592) (lf 864777994169024542) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159329734800) (lf 1098997064589541464) (lf 123159329734800) (lf 123159329734800)) (lf 7986798647)) (node (node (lf 47830433718279) (lf 1008901984982138926) (lf 47830433718279) (lf 47830433718279)) (node (lf 106115288719541) (lf 109956397858856) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384969) (lf 140749837549582) (lf 14564384969) (lf 14564384969)) (lf 3244303))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 7526983229984559317008) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 7379562420672666271798) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 13960265798) (lf 7047258149) (lf 7047258149))) (node (node (lf 900803497552822404) (lf 3219847) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511141) (lf 918817891967893528) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906121) (lf 13154345028) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726061) (lf 140751985311832) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206178758790) (lf 918841536971112478) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11363464594523139899412) (lf 783713201815928862) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443449541) (lf 130851011411976) (lf 16443449541) (lf 16443449541)) (lf 206716105719896)) (node (node (lf 118209782161559) (lf 864791194952532022) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 810742496161595436) (lf 417835) (lf 417835)) (node (lf 1007699) (lf 936857584076898324) (lf 1007699) (lf 1007699)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 6641611572038928285712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 8265042170506912530496) (lf 15369543813) (lf 15369543813)) (node (lf 7449944167) (lf 129757942218856) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957189) (lf 864770297789153296) (lf 1140957189) (lf 1140957189)) (node (lf 61027123585063) (lf 7379481339386699038744) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 2097275) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 1098992671576195142) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 936828446616682632) (lf 105557613084712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 7379562407478526738462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 936856483759947784) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248936159)) (node (node (lf 48929945346057) (lf 105558351282211) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 918828887218683948) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 91270471270436) (lf 6510338079) (lf 6510338079)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 819734302253563920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1008923970718318670) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1044931881579905060) (lf 16577781959) (lf 16577781959))) (node (node (lf 918813498284261508) (lf 774708756306296856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697804) (lf 891820486613844036) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1108019665060905138)) (node (node (lf 3556941829) (lf 900814494413422636) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091751) (lf 864785690750451752) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 140749300662284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227907)) (node (node (lf 972861642219094152) (lf 112161125417036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309023) (lf 7896026214343152943150) (lf 4228309023) (lf 4228309023)) (node (lf 193520556802136) (lf 127554489745446) (lf 193520556802136) (lf 193520556802136)) (lf 3440943)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 999886538786652302) (lf 6641512492847125954576) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557171377) (lf 7527136372163099492404) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892515) (lf 15839199340) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209030) (lf 3309941) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 10403086356) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 130854233178222) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 774708756708950046) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717953587) (lf 6641602572536254922782) (lf 7717953587) (lf 7717953587)) (node (lf 7718232147) (lf 76974940848136) (lf 7718232147) (lf 7718232147)) (lf 16577880247)) (node (node (lf 30238650327047) (lf 864790095440904244) (lf 30238650327047) (lf 30238650327047)) (node (lf 105565532897460) (lf 117653516173352) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101272265) (lf 82473304375316) (lf 15101272265) (lf 15101272265)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 864770297587630096) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 17181491270) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 878285499884830736) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 6420241640352802766872) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 1704059) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307497500845) (lf 114362498351174) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 149534722342920) (lf 963857187447791646) (lf 149534722342920) (lf 149534722342920)) (node (lf 101716973740197) (lf 7084360459103108497438) (lf 101716973740197) (lf 101716973740197)) (node (lf 118761350267028) (lf 7969732104954111623176) (lf 118761350267028) (lf 118761350267028)) (lf 17248985325)) (node (node (lf 118208171532423) (lf 100060793167926) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 7379517379178834346028) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 11812388886) (lf 1827019) (lf 1827019)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 783705505234534416) (lf 30239724199943) (lf 30239724199943)) (node (lf 56630687899719) (lf 963875879145553984) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927751) (lf 17181769832) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020005381) (lf 107212048023568) (lf 3020005381) (lf 3020005381)) (node (lf 11142328842320922066958) (lf 8264925054926368129048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939107644646129676) (lf 1044925281758674980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317522370664) (lf 1071984268622545000) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1543675923) (lf 13086867496) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 8265006123018195828766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 8560262102494514708488) (lf 119311441748167) (lf 119311441748167)) (lf 140753999085758)) (node (node (lf 1261056275853262856) (lf 963875879145439267) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 499757) (lf 1008900880974069804) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 13959987236) (lf 15101321431) (lf 15101321431)) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 7527136352371890192400) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 101165472743432) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 140749837729828) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 864774695634100248) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 7896071238244798824472) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879339946054) (lf 1044942876092203076) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1675403390463279156)) (node (node (lf 12147925139) (lf 1008900880973979692) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 900815587817930792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 91268994875406) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 1302683) (lf 1008918479804039244) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 864786791201767470) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 1507504) (lf 141302345441489) (lf 141302345441489)) (lf 3309875)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 684626313432203280) (lf 303139) (lf 303139)) (node (lf 9445602264933595545776) (lf 900818886755680308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990851) (lf 2097336) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3309943) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856059428) (lf 7526983234382605828120) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 1044920335768289302) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1044942877501489220) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 878301993499017246) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 7527046288075924013086) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 91268592222216) (lf 16309215443) (lf 16309215443)) (lf 1112522164304265398)) (node (node (lf 84023517546404981246148614) (lf 918841538447507508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532881048) (lf 6715398563727063498796) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627905540248) (lf 135249863294996) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 6641602564839673528336) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 15973613678) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 774708755769425936) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 7379472332187444281368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 15570264168) (lf 5302231115) (lf 5302231115)) (node (lf 7449960527) (lf 1071984267011932264) (lf 7449960527) (lf 7449960527))) (node (node (lf 114908697059469) (lf 1008893184392585246) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573461) (lf 7896017198347805163550) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 101166882029576) (lf 1761367) (lf 1761367)) (lf 17181868268)) (node (node (lf 7895918115861830975622) (lf 1008906378532118582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 8264961094718503436332) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 127553416003606) (lf 1663131) (lf 1663131)) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3391835) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 7084360451406527102992) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7896125307828606435400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 135255903092846) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 1008895936393117712) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510351) (lf 810731501045317656) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 114360350629926) (lf 130305886871749) (lf 130305886871749)) (lf 1990771)) (node (node (lf 12013723795) (lf 123151745310760) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 918821190637289502) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804250415303) (lf 11812306956) (lf 135804250415303) (lf 135804250415303)) (lf 2105569)) (node (node (lf 101715094462601) (lf 1008911876090257472) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 7527082325669036064814) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 135250937036836) (lf 14967038111) (lf 14967038111)) (lf 3457321))) (node (node (node (lf 13355901063) (lf 3359083) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 972862740790706184) (lf 48933166948361) (lf 48933166948361)) (node (lf 860201) (lf 9076770951952484466724) (lf 860201) (lf 860201))) (node (node (lf 25840603766799) (lf 900827138058944536) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524526737) (lf 8265042148516679974936) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920488879339913230) (lf 140750642700356) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2007269)) (node (node (lf 12147925125) (lf 864786790262095907) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322663) (lf 864791188308672552) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 108861181181966) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 156136825323532) (lf 123151745400867) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564855) (lf 7896107279136445759534) (lf 1564855) (lf 1564855)) (node (lf 140752589668560) (lf 14496956504) (lf 140752589668560) (lf 140752589668560)) (lf 3473717)))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 6641539514444890226704) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901296) (lf 8265060178308352278580) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 127556503011396) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 774702701744554008) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 1441915) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693613) (lf 118761215885400) (lf 7315693613) (lf 7315693613))) (node (node (lf 711647915559436422) (lf 878307491057238046) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 6641611579735509680158) (lf 1482805) (lf 1482805)) (node (lf 14564352149) (lf 108860778528776) (lf 14564352149) (lf 14564352149)) (lf 7852597337)) (node (node (lf 100615985504407) (lf 1008905283517022260) (lf 100615985504407) (lf 100615985504407)) (node (lf 1007677) (lf 7895990184446622285868) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 1044931880506163220) (lf 1007709) (lf 1007709)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 7527046280379342618640) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112713432342661) (lf 8265105215404137693238) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 127557845188696) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 878300893047848976) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 8264916047727113371672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 16375570548) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 936857587298123844) (lf 7449731119) (lf 7449731119))) (node (node (lf 97316510998665) (lf 107214061027368) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025317) (lf 7527091324072197799966) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 891813890416492552) (lf 65426781003847) (lf 65426781003847)) (lf 16376496316)) (node (node (lf 7896026205551422750854) (lf 900827140743299136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 7896071249239915102252) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 7969732112650693017622) (lf 761933) (lf 761933)) (lf 3522847))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 7896017190651223769104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963880284776317062) (lf 8265105225299742343240) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 17181884534) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 734173610880778264) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015240155279) (lf 7379517368183718068248) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 13960151195) (lf 130306155323533) (lf 130306155323533)) (lf 16443662515)) (node (node (lf 1677893651) (lf 819749701120606252) (lf 1677893651) (lf 1677893651)) (node (lf 11437512784544503480342) (lf 1008893184392675358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164759) (lf 130851279847436) (lf 135804116164759) (lf 135804116164759)) (lf 3162371)) (node (node (lf 119307280490633) (lf 963880277192015939) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592311) (lf 7084369475098456277038) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 107763280150566) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506477))) (node (node (node (lf 40134925950983) (lf 3211631) (lf 40134925950983) (lf 40134925950983)) (node (lf 3154468875) (lf 7896125277042280857616) (lf 3154468875) (lf 3154468875)) (node (lf 12101532535098123534344) (lf 140747891343368) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108541542600) (lf 1044931881714122790) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789794827) (lf 107212584894488) (lf 43432789794827) (lf 43432789794827)) (node (lf 105564995961004) (lf 963853888912998424) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556881) (lf 1098987168984891462) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 47830433718291) (lf 95668451000366) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925142) (lf 105558351282216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 130851414065166) (lf 6510288921) (lf 6510288921)) (lf 3260681)) (node (node (lf 1288063580368977934) (lf 1008923970718318627) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581121) (lf 963865983540903982) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 16376004724) (lf 1892581) (lf 1892581)) (lf 3424567))))) (node (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 684626310882066448) (lf 105014031999119) (lf 105014031999119)) (node (lf 21475369022) (lf 7527091336166825705524) (lf 21475369022) (lf 21475369022)) (node (lf 1925351) (lf 1704120) (lf 1925351) (lf 1925351))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 711652306692849688) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 738675560569667598) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1044949473900167206) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 1008889885857701912) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 900806791724859422) (lf 1466419) (lf 1466419)) (node (lf 123159329702032) (lf 140751984877656) (lf 123159329702032) (lf 123159329702032)) (lf 7986667575)) (node (node (lf 47832447000599) (lf 1008901980485607470) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 963880277192015912) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 1044949472289554446) (lf 14564384921) (lf 14564384921)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391493) (lf 711647911196475408) (lf 24741763391493) (lf 24741763391493)) (node (lf 1614019) (lf 7527136373262611120182) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 118760544075846) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803498022609030) (lf 3416479) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390243469) (lf 83568118530072) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 13288824902) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307900154029) (lf 140753059053672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 89620801503262) (lf 1187857) (lf 1187857)) (node (lf 11363716799950764785700) (lf 7895990176750040891422) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14564237461) (lf 135249057988616) (lf 14564237461) (lf 14564237461)) (lf 206715971502168)) (node (node (lf 100615985488019) (lf 864791188510081078) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007659) (lf 7896017206044386557996) (lf 1007659) (lf 1007659)) (node (lf 1007691) (lf 8560181044298291658772) (lf 1007691) (lf 1007691)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 6715398548333900709904) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 918839882334961728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 130857453863016) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020038157) (lf 878307490117713936) (lf 3020038157) (lf 3020038157)) (node (lf 61026049777679) (lf 7527055291976643887128) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 747687708499165220) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449976937) (lf 140751448621126) (lf 7449976937) (lf 7449976937))) (node (node (lf 936845489248256140) (lf 107215269134376) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424759956) (lf 7527136360068471586846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 936857583271591944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248936127)) (node (node (lf 48929945329673) (lf 105564055650368) (lf 48929945329673) (lf 48929945329673)) (node (lf 532541) (lf 7896125292435443646508) (lf 532541) (lf 532541)) (node (lf 6376054863) (lf 11812503588) (lf 6376054863) (lf 6376054863)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 7896026197850478526480) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 10402988040) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 1107982276363206692) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 878296495538143256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 7379562404179991855128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062962225558880396) (lf 114362363895876) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007157)) (node (node (lf 10182836929063844724740) (lf 94568939372588) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 1008900880973791272) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 140751448145932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 1008918473160097827) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228243487) (lf 8264961095818015064110) (lf 4228243487) (lf 4228243487)) (node (lf 123710025179345) (lf 130853024677926) (lf 123710025179345) (lf 123710025179345)) (lf 3457327)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 7084234350616960499728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728433) (lf 864790089736650804) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 15973417070) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869320014209028) (lf 3162487) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 6715326495137909162008) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 101165002874900) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 135252279689334) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387275) (lf 878296495940796446) (lf 96216999387275) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 6715389548831227346974) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761491) (lf 81372987424776) (lf 1761491) (lf 1761491)) (lf 16577781975)) (node (node (lf 47830836371463) (lf 864790088998453300) (lf 47830836371463) (lf 47830836371463)) (node (lf 864792845495992472) (lf 123151745400872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272217) (lf 11812372500) (lf 15101272217) (lf 15101272217)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 79170072018960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 7527172402059630149686) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 14497218648) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 734173610343907344) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884133) (lf 6641602569237720039448) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 14496784472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906480301) (lf 1044943977549987910) (lf 15906480301) (lf 15906480301))) (node (node (lf 149534722326536) (lf 963877533244899358) (lf 149534722326536) (lf 149534722326536)) (node (lf 134702591025331) (lf 7379508364282998194206) (lf 134702591025331) (lf 134702591025331)) (node (lf 134154915823764) (lf 792724803009429512) (lf 134154915823764) (lf 134154915823764)) (lf 17248985277)) (node (node (lf 118209782210711) (lf 963877534855512118) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 7527091331768779194412) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 12349259798) (lf 1826971) (lf 1826971)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3211609) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 7895990169053459496976) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 1008911876090347584) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927719) (lf 130857722298476) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489029) (lf 963859940119330832) (lf 5167489029) (lf 5167489029)) (node (lf 11142328850567594852366) (lf 6715425574329711493144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 1071946881670430756) (lf 114912724082885) (lf 114912724082885)) (node (lf 24696963180) (lf 140753059315816) (lf 24696963180) (lf 24696963180))) (node (node (lf 3422724115) (lf 117658683621416) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 7527172388865490616350) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 6051171644292049518604) (lf 119311441748119) (lf 119311441748119)) (lf 140753998954686)) (node (node (lf 1261056275853246472) (lf 963875879145463872) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559221) (lf 8265105209906579554348) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 118758262374436) (lf 1843423) (lf 1843423)) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3260771) (lf 11208351879) (lf 11208351879)) (node (lf 1333122667058085924) (lf 864770298527350800) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 48933166964745) (lf 882790748243132424) (lf 48933166964745) (lf 48933166964745)) (node (lf 860263) (lf 7969885242734605287460) (lf 860263) (lf 860263))) (node (node (lf 1171471) (lf 864774695835664408) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 8265006119719660945432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322848423038629232654) (lf 1044942873944719428) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 2007283)) (node (node (lf 99516071190661) (lf 1008913530458210348) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 1008901980485435432) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348809) (lf 11812323342) (lf 53332287348809) (lf 53332287348809)) (lf 3449251)) (node (node (lf 1269907) (lf 117653516173347) (lf 1269907) (lf 1269907)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 1153045214564909264) (lf 13154779204) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 7895891089861657165840) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 8265042163909842763828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 108864805060676) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3375481) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532857727317475340) (lf 711652309242986520) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 11007123492) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 1107993272284790852) (lf 7315742797) (lf 7315742797))) (node (node (lf 96217938911371) (lf 864777994168983582) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 774706002561171486) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 11812274184) (lf 14430134419) (lf 14430134419)) (lf 7986913385)) (node (node (lf 87421443301523) (lf 98966985883700) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 7084333445201925619756) (lf 516157) (lf 516157)) (node (lf 778333) (lf 792723704303091732) (lf 778333) (lf 778333)) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 6715389541134645952528) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 8265060179407863906358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 16376266868) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 878296495001272336) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 7527046284777389129752) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181279307) (lf 15838961772) (lf 7181279307) (lf 7181279307)) (node (lf 7449960495) (lf 1108013064030961768) (lf 7449960495) (lf 7449960495))) (node (node (lf 97316511015049) (lf 1008913529518686238) (lf 97316511015049) (lf 97316511015049)) (node (lf 103916265447589) (lf 8264952079822667284510) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 1044931879700856840) (lf 65426915254343) (lf 65426915254343)) (lf 140753864851644)) (node (node (lf 7896026205551489900690) (lf 1008913531129298998) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564827) (lf 7379562415175108132908) (lf 1564827) (lf 1564827)) (node (lf 122059885199514) (lf 135249997512726) (lf 122059885199514) (lf 122059885199514)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3473755) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 7379508356586416799760) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 8265060189303468556360) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 17181818990) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 1008885487811190800) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155303) (lf 7896017195049270280216) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871693) (lf 972868787232243750) (lf 130305886871693) (lf 130305886871693)) (lf 7986913395)) (node (node (lf 14161207443) (lf 123158389325864) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 7896125284738862252062) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441649815) (lf 12349177868) (lf 119311441649815) (lf 119311441649815)) (lf 2105537)) (node (node (lf 119307280507017) (lf 1008913531800387648) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548469) (lf 810743595673223214) (lf 1548469) (lf 1548469)) (node (lf 1826975) (lf 17181212708) (lf 1826975) (lf 1826975)) (lf 3375405))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 900799095546380304) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 972852294557827080) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 1153049058962374692) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789811215) (lf 918841536568459288) (lf 43432789811215) (lf 43432789811215)) (node (lf 106114751783057) (lf 918817892102406168) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644899552838074382) (lf 114362497851462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443547829)) (node (node (lf 810731505810817156) (lf 864786796906020910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 1008906378532012072) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 13959806990) (lf 48934106505241) (lf 48934106505241)) (lf 3383707)) (node (node (lf 156136825651220) (lf 123156241842254) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819226783) (lf 8265042160611307880494) (lf 12819226783) (lf 12819226783)) (node (lf 140752589619408) (lf 15570698344) (lf 140752589619408) (lf 140752589619408)) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 6715326490739862650896) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 963869282075787316) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 130855037943876) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 3506553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577771) (lf 783709901133512728) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668971721) (lf 1507483) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 135253890302070) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 900806791725080606) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 29140480991253) (lf 7084333437505344225310) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443400389) (lf 13959757832) (lf 16443400389) (lf 16443400389)) (lf 1693418338862825560)) (node (node (lf 118208171548823) (lf 1008905279020490804) (lf 118208171548823) (lf 118208171548823)) (node (lf 516147) (lf 8264925065921484406828) (lf 516147) (lf 516147)) (node (lf 778315) (lf 140749300727828) (lf 778315) (lf 778315)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3457359) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049378) (lf 774698305979777040) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490495621) (lf 7527172407557188288576) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 134154915053656) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957195) (lf 819744752043212816) (lf 1140957195) (lf 1140957195)) (node (lf 1433647) (lf 6641611576436974796824) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 16510050422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13503516619794991923246) (lf 1044949475913433156) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114910844559501) (lf 98966985670696) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025301) (lf 819741998834958366) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 114361558433800) (lf 47834326425623) (lf 47834326425623)) (lf 17249001711)) (node (node (lf 1253401) (lf 918839882200645667) (lf 1253401) (lf 1253401)) (node (lf 855787295240175770) (lf 8265006130714777223212) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826911) (lf 9076536757075279380502) (lf 1826911) (lf 1826911)) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 8264952072126085890064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035937878814244998) (lf 963882476215320652) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 792724804888477732) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 711652308504789016) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 7527091320773662916632) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 127555698122856) (lf 130305886822541) (lf 130305886822541)) (lf 16577880275)) (node (node (lf 3556941843) (lf 864785690750451747) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957927) (lf 8265105202209998159902) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 135249326424076) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 119309428007061) (lf 963880284506996808) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 7379517380278345973806) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 108862791794726) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522861))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 7181033515) (lf 8265060158517142978576) (lf 7181033515) (lf 7181033515)) (node (lf 12101532535098123517960) (lf 10403020812) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638249672) (lf 114361558679590) (lf 15638249672) (lf 15638249672))) (node (node (lf 43433863536651) (lf 963853888912908312) (lf 43433863536651) (lf 43433863536651)) (node (lf 97318457409680) (lf 1008889885857792024) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 118761215451224) (lf 123709085524113) (lf 123709085524113)) (lf 7986896983)) (node (node (lf 17044108140551) (lf 107214061289518) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076626847213796245654) (lf 963875879145439272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 135249460641806) (lf 5973286937) (lf 5973286937)) (lf 3293449)) (node (node (lf 1288081172555022350) (lf 1008923975214694486) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926223028284) (lf 1008901980485697582) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 16510222454) (lf 1925349) (lf 1925349)) (lf 3506487))))) (node (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 6346364587667236257808) (lf 122606218043535) (lf 122606218043535)) (node (lf 21475369020) (lf 8264961099116549947444) (lf 21475369020) (lf 21475369020)) (node (lf 1990887) (lf 14497022040) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 6346391613663047041048) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 1044920335231418382) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726091) (lf 8560262118987189125158) (lf 15906726091) (lf 15906726091))) (node (node (lf 81604190059559036492267526) (lf 1008913529116033048) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 1008893184392364062) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 1071984265065775208) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 13798700558169410289718)) (node (node (lf 30238650327059) (lf 1008913530592428078) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719513) (lf 1008916274136809512) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 140751448162318) (lf 123709622509721) (lf 123709622509721)) (lf 3408145))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 29139809902597) (lf 7895918111459421437968) (lf 29139809902597) (lf 29139809902597)) (node (lf 1630403) (lf 864791189248278582) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 127556637229126) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803498022609028) (lf 3383707) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577765) (lf 963853888912687128) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 13288562758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676941) (lf 891820490707484740) (lf 15906676941) (lf 15906676941))) (node (node (lf 9346855575561) (lf 86866653634590) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950764785684) (lf 8264925058224903012382) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443285653) (lf 17180983304) (lf 16443285653) (lf 16443285653)) (lf 1007731)) (node (node (lf 118208171532435) (lf 878307492667850806) (lf 118208171532435) (lf 118208171532435)) (node (lf 11585104751533025017898) (lf 8264952087519248678956) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12765696389844770111562) (lf 8781713109969049321492) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 7084333429808762830864) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 134155988795496) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 900827137522073616) (lf 5167521805) (lf 5167521805)) (node (lf 11142112669538808283150) (lf 783709903281045528) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249052438445024641036) (lf 101166076878884) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 202317522370664) (lf 1044953874765250648) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 936845489248256136) (lf 109955995164712) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002839869819446395028) (lf 864777995108745246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 972891877848842248) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577847487)) (node (node (lf 1261021641035644936) (lf 105558351306816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 12349374500) (lf 6376054815) (lf 6376054815)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 8264961079325340647440) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 738675560167014408) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 140749300858916) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 783715955561054232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 7527136356769936703512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027648652) (lf 972885282054144068) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7852679221)) (node (node (lf 99516071190675) (lf 1008900880973791267) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 810743593928343592) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 828743704826249230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293443)) (node (node (lf 972878684850667656) (lf 1008918477656555596) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575607) (lf 7379562416274619760686) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490649) (lf 135251071254566) (lf 141302345490649) (lf 141302345490649)) (lf 3506479)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 7379382255796850196496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197695665) (lf 7896071253637961613364) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 16376070260) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 7084261376612771282968) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 10403102742) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 17181376688) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365063) (lf 783715955963707422) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 1990867) (lf 82472499068936) (lf 1990867) (lf 1990867)) (lf 16577781943)) (node (node (lf 47832447049751) (lf 878307492533633076) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717040857240) (lf 1008923970718318632) (lf 101717040857240) (lf 101717040857240)) (node (lf 14564270233) (lf 12349243412) (lf 14564270233) (lf 14564270233)) (lf 3178773))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 963849490866176016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755778) (lf 900819986267308086) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906709733) (lf 15570960488) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 878288798419763216) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 6715389545532692463640) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 14496522328) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1067481769849749676) (lf 127557308973160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 1008893184392323102) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 134154513055892) (lf 936839991085285384) (lf 134154513055892) (lf 134154513055892)) (lf 17248919741)) (node (node (lf 118209782145159) (lf 1008906378532012067) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 819749695416352812) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 108861718052886) (lf 1728715) (lf 1728715)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3277145) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 8264925050528321617936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 8265105220901695832128) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798663) (lf 135255768875116) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167751181) (lf 963849490866397200) (lf 5167751181) (lf 5167751181)) (node (lf 11142328850567594819598) (lf 7084360455804573614104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323595) (lf 1071946879522947108) (lf 130306155323595) (lf 130306155323595)) (node (lf 24696963176) (lf 140753461969006) (lf 24696963176) (lf 24696963176))) (node (node (lf 10134659219) (lf 123151745089571) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 900806792127774750) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881991) (lf 90169349013516) (lf 122610110881991) (lf 122610110881991)) (lf 140753462083774)) (node (node (lf 84122774184073) (lf 963877535526600768) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 6715425586424339398702) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 127554355527716) (lf 15101321375) (lf 15101321375)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 1333122667058085896) (lf 7896071233846752313360) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 57729259986953) (lf 891797947497889800) (lf 57729259986953) (lf 57729259986953)) (node (lf 860261) (lf 9076689887159191650340) (lf 860261) (lf 860261))) (node (node (lf 43431850270731) (lf 878307490654584856) (lf 43431850270731) (lf 43431850270731)) (node (lf 8781505959233624260750) (lf 900803493592891416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 1098986069473263684) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16443662517)) (node (node (lf 10268876933) (lf 810743601377476654) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418967) (lf 864790088797028392) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288983) (lf 12349194254) (lf 6510288983) (lf 6510288983)) (lf 3482023)) (node (node (lf 1269899) (lf 117653516173379) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 8265006131814288850990) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062288) (lf 13288996934) (lf 123709958062288) (lf 123709958062288)) (lf 3391797)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 8264825971336519286800) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 918833285265195060) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1597603) (lf 13960249412) (lf 1597603) (lf 1597603))) (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532865973856059404) (lf 7895918115857467949080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906181) (lf 11141341222) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742765) (lf 1044943977013116998) (lf 7315742765) (lf 7315742765))) (node (node (lf 96217938911367) (lf 864780749256523806) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 7895981169550786134046) (lf 16308953267) (lf 16308953267)) (node (lf 14564352197) (lf 12349145096) (lf 14564352197) (lf 14564352197)) (lf 7986913369)) (node (node (lf 100615582834835) (lf 98961281540148) (lf 100615582834835) (lf 100615582834835)) (node (lf 499763) (lf 7379481350381815316524) (lf 499763) (lf 499763)) (node (lf 761939) (lf 8781388850795878055956) (lf 761939) (lf 761939)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 7084324422609508073488) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 963870381587415094) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 16510484598) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 783715955024183312) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 774702704026288152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181295691) (lf 15972917358) (lf 7181295691) (lf 7181295691)) (node (lf 7449927759) (lf 140753059119208) (lf 7449927759) (lf 7449927759))) (node (node (lf 114908697059465) (lf 94568939094056) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859493557) (lf 7084369466302363254814) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 1107982274484158472) (lf 48934106488855) (lf 48934106488855)) (lf 17181868220)) (node (node (lf 7896026202252887867526) (lf 900825483422728227) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 7527136367765052981292) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 17181098006) (lf 6510321741) (lf 6510321741)) (lf 3473695))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 127005338427527) (lf 7527082309176361648144) (lf 127005338427527) (lf 127005338427527)) (node (lf 118210990497927) (lf 963880277192065096) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 135256305746036) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 1008913528579162128) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 8264952076524132401176) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 1044926383417786406) (lf 130306155323589) (lf 130306155323589)) (lf 7852679219)) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8265060166213724373022) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415255) (lf 13959790604) (lf 135804250415255) (lf 135804250415255)) (lf 17248821441)) (node (node (lf 119309428007063) (lf 109962102161480) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548461) (lf 7896017207143898185774) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 11812519974) (lf 1843297) (lf 1843297)) (lf 3391789))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020251147) (lf 8265042144118633463824) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 1044920334828765192) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 101166882275366) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43433863553039) (lf 89620398850072) (lf 43433863553039) (lf 43433863553039)) (node (lf 106114751766673) (lf 7896125281440327368728) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 972886379418288198) (lf 123709085556937) (lf 123709085556937)) (lf 2007221)) (node (node (lf 1237015) (lf 864786790463569966) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 900825483422728232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 118756785979406) (lf 5973401625) (lf 5973401625)) (lf 3178761)) (node (node (lf 156136825651212) (lf 123151745400899) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564847) (lf 7896125293534955274286) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 15839133804) (lf 942181) (lf 942181)) (lf 3359031)))) (node (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 7084261372214724771856) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1008905279020580916) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 135253084520516) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3539321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 864774695634141208) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 1507451) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429720636300764741676) (lf 17181573296) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206245908618) (lf 900827138461597726) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412517) (lf 7379481342685233922078) (lf 64324987412517) (lf 64324987412517)) (node (lf 14161584277) (lf 118756383326216) (lf 14161584277) (lf 14161584277)) (lf 206716105818216)) (node (node (lf 100615582834823) (lf 1008913530995081268) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 1044936278552674324) (lf 1007711) (lf 1007711)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3490127) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 7895981161854204739600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369609413) (lf 900825483825446976) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 135254426697816) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005387) (lf 864770297587589136) (lf 3020005387) (lf 3020005387)) (node (lf 25841409253391) (lf 6715398552731947221016) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 16509788278) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 972891882009591878) (lf 16040943791) (lf 16040943791))) (node (node (lf 114910844559497) (lf 105557411561507) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322458773) (lf 7896026205547059920926) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1044936277747367944) (lf 65426780905495) (lf 65426780905495)) (lf 17249001695)) (node (node (lf 13745439023113) (lf 918839888039215168) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 900814488709169196) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 140749837615126) (lf 6510338135) (lf 6510338135)) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 7084369458605781860368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 1008918473160114252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 7969741127546529169444) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 878288798956634136) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218744414351) (lf 819738700300075032) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027697860) (lf 17181376667) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577880243)) (node (node (lf 1677893637) (lf 864785697394393132) (lf 1677893637) (lf 1677893637)) (node (lf 101717107957911) (lf 810742494416699432) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 17181016076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139)) (node (node (lf 119309428007049) (lf 1008916274136809539) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 7527091332868290822190) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818524) (lf 13960003622) (lf 193520556818524) (lf 193520556818524)) (lf 3359023))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745468587) (lf 963849490866487312) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1044920335097200652) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638233288) (lf 1044936279760633894) (lf 15638233288) (lf 15638233288))) (node (node (lf 25840603750407) (lf 963877532842246168) (lf 25840603750407) (lf 25840603750407)) (node (lf 864788446912544912) (lf 8265105198911463276568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123159329734856) (lf 127557308735592) (lf 123159329734856) (lf 123159329734856)) (lf 7986896951)) (node (node (lf 30238650343447) (lf 963865983540813870) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1008911876090232872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 17181032462) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326217)) (node (node (lf 1288081174635470870) (lf 1008923970718318659) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 175926223028284) (lf 8265105211006091182126) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 2097328) (lf 1990885) (lf 1990885)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p33948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404e2ea820ca0233d3c41145518b56137a2a6c5510a9a16d2807c41d0c5210d22b3c72f077915962b285a90acd3da603a8f68a01b1614805c50d0ac5223e327853f08a51df642c877c86ff075403280a286fb0df41d8837e8f07223c3c15009801200140d85007800a06ca22cc42708b11e5e43e879688bb128c052434b80de11721a3c34b07560d1a7a6c0751e9940160ce85d30ac5400e2a98458a003124c7ffc6330ced06e66c781c51c0d06d60dc801103693ff668b8e0904d6371a7fdc3df0b863e927fcc14f02e917be2c585ee9fef17c424f85f29feb0ea47f9c7530e9d1f6644287d88fbb204c3ee4ff184ea0b32121c64104853fbe28f85b49fdb02bc070420f875e0ea42e7820e9fd717342f74fe987de0dda7f3c14f036508b6109802d051e08b27f2c0af02313f8e05780e482ab07ac0aa85b49f030fa47c04fe1823a0a0405782b88ff7226c3fd4fdf8a1e1b8a7eec0af02353f6e10e828100413f1602a8fc49fb30fa42084fd780261862228c41f08a13f563bc80869fa7107c03084529fa318ac11886eb0f86222643e88889f9f0c3c1de4fcd8436198430c4fcb8f921dda3dfc0870f7e3f2645187789f8f145c2da4fc5883e11440438821904222843bb46dd8c321b742da4fc3892e19da7e0c6550cf13efe00187bd11421d6a7dec5c10bb13eee42e85dc9f730f742004899878a10023b6c76d11313ede3398724886710742194fb5914220827d9cdc51bea099c6eb4fb1842608b27d7c6550ced3eb619683bc9f5732f4656871919613ea637b8736898f12cc2db84c69f4f06742e9821081d717541fc874e81cf039c00380ea9df30fc477c4fa59f2e17727d1c43909c13e862e887110e993e7e1f1817f03fd3e761f2810504013e6e37986ed0c313e662ef8f9788063e564318865101d08360f5820c9f270fb42e687570e9a19741e887390d0a106a7aec5cd1eb93e0613f82f105d53d763ab8ddd87da1d3a6d4c5451ae721143da441b8e6e1ce436c86370c31106610c803b0c7e0cec12040a788360ea420c40a5814e0014052476180ca02923afc0030ec21d7a268c0b309a20392230c07308c11e7644d879c88c3109c2ae866308c135a61fb8750824301440298055009e01340908d731b5e37bc6ee82d70436380c1b2825a8f8f188c1164121824a0144029804f009a109c3e38c8f1ad236a46d582d70cce04842308f5d0ba60fc410647c780a601343e38ddf0cce3e4470247c7824a014c027804d1f021f1c3338f911f2a3e4c6b74f958cce3e4416b8d6e9f23086c7c84f81884e375c3338f809f273d743338427024206b42304f9186ca09827c7c3f30e953e36244867c9f1714742da4f898436196c12f4f87862e0ef27c2c30f06f13e0e14582fe9bc3053c0db47c7809a116c3e38de088b7109c22d47c7809a1f1c6f184271f0a11843318f829f0b01343e38de30aba3e0e38c8de69f031f1c7b884611bea121c2ae8df30e3237f27bfc425043201240104f7d8a1a16d23c8c8a30f213dee32080490889207642c881c9ef3228c3df4f778db21c4a22dc555090e116a3e3c4890cb23dc23b5c15107790b563b587c6817307bc05c42d185aa0b441de484f90fa213a7bac0b702353dce213845a9ee3109c22e4f69884e3da23b9c7bb0bbe1dcc4334f658b8617245e547b19eca1ec27b7c4ed1edb1dbc3db4f6b8c761aba131c2630cc219943a84f698cce11727b3c66504c120ee2e085b909da177c41d8f65914e216a7b1c16902de00827b0c42708c13d7e213866708c13d7610d866704c53d6e27b84e09eb314342974f578c4218943684f558faa3d4e453883a8f2721f43c94877911e21da7a8c7550d5a2ef27a7c8a3102d3d3633382609087229c421483d8f4e21723b7c76f10791f5e45287d69e973d242a4484990ca2122422c76d10893d2642488650ff93d1e40e88590f893d160f581ef02353d0e33982231cc53d0613f82e69e7f195c33b467f9c121c6c703467d8cfa17ec33f4f3d8446371a79dc3bd04420c141924f3982e611042984f378d9a220e3b788829e6b0e247704f3387023cc61db82ee9e5f087410f83bc9e5b09fc15b4f2b818a04a2794c3d70d5a1cea793c6730d9d3c9638b87151c753c8e035811a9e430f6c77d4f1f81da1dbc3c481289e3b20243d3c8a50f4d3c6e076878b901e04a43b8c7710f153c6637d86b10ea13c5e08b820e82ab05541064f15864e3c4e40487ef914a1fba788c429085616d2787c307064d3c3606f823305713c2e1958f029e130c3c7814f0781ea3bb2782c0f50b923bb2781c27f07a60ef2780c3690ea13bfe2ca8ee28eeb1dd442185449dfb0f741ed8bdc8fbf1c141ff88070eea1f7c3fb82cd07460d5a77dc30706ad3be60f5819b04193bde3de87c991421f22434c1050d7635ea08fc11f001e0482408c77310211fa63b987e88ebb1d7443485f88fcb22143f24ef5914e1f7a779c14f00413bc60f5820e9ddf14342964eed87be3bae2018ee984023b9e4038ee5914e1ec23dcc8650f713b8e2cc84f09dc30f342084edf87a60aca76ec3dd0f5b0f1420180c5101e07dc3b887ac9db703140fb8ed982521e9c45287869daf17042ef44078c1a18140f5820d033a066c3894405880e0e542024ed58b720f140fa4ed38b860f7c0ff45e38d761b3a2f0c5e30b2a1782768c3db0809) (ReplayFast.packedGroup 6 0x153c2a585b4a2030b5c81b50ff8c66124c432c04310c943f631a8339048143ee3168432a1db196487650f58c9a008c09390f4a1f312e434850f78cb20d2a3e1c7c302c943d616280871f96093a879c13d060543c624e867aa1df127433e50ed89120d2a875c1390239098687482610bf6090411f832b05360b441de836304b543a615183350475439e333825ea1cb0a6c1de50e38046049c870c04f08a2208404250df8f02034286ec5eb0a09436e31f8240a1b30c3c1f7837aa1af0f4c79650d581ba139a869c1711ddd434603281d30145433e31a823ea19b207c16a822ea19718b47d88f4720e5432680e825f04823c2411f50c78c820902862c2a5047d430e03281d3013941f620f907d20d1123e034848f0141430625f85008f871e4c3e150bf807a126c05050bd85ba047285dc2dd206d42e63238269049d42263bc87771ef21f241178fb1049e09441e3831d04ea0f843b287f906ad410e029826920d536f63e48dbd203e005c8444dbd8ca601843e49043049d0aee0a782bb1fcd223e171888e9b7736ec29b8dbca0d3017c83450b7854242d634480b088270f9c20950b38bba1fac42e50b1861e0d02857c66504bd42b618b8fde9cdf0a1c30c40b181620a226dcce6f1b7142ae32a902ca15316a429550a78c5e3f02516c673145942961f983bca1473c241c850a1881e0c0a84fc35f036d427619e8528a137197c7b0509987f242562ea8ef0a1130d340db504d82d6055a7e8c3a9070104267e88108a02316ac2f94e7380ce028a6dec53f1ce536ee6dd85351b793f463c187629f2740442294f518a563cce2d784e09e2f17541054edb80ce2242737c5370a7239ba578c4bb0171229e1f78f32914b15bc2bd8af0914318bc33b489b8c721112449c5cf1de1224616c888f8cc2097a442c66708bd21f60e0904c90e7084c7e848718ea63d42437c3cb1db521b602f889284c7086c131467f8cfe383a432c4252129218e20f888e8f8f084c3e348599f263d72118c213046108be109822e885f10742174431883a10c221bc41d086d114e20f8452849f0854127485787ea3c5a409c47121111eee40987ba8f5f204c3d747a390261e8a3c6c8130f1920fe4328862906f219441f480590ca20da3d0c8650f411da640287688eff20143bf476790b21d9a413c859104d20d64428834905f221441747d3910a1f4a3c4c8850f1120b644d882c8fe3226c3f847eb914a1faa3b2c8a50ec920ce45288328d07229c3414801914e20023fbc8a70fed215643e88908eb722843ad468390e61a0a2fcc8710bf1214e43785f890a321b42fc45a790ae169a401c8550b4d200642885a68fd7214c2d343a790060e9a3b2c801074d0c363f5830c80071d9400147638ec6000a3adc75b00051d9e3b380028ed31da400150978cbe1162228c05b08a111760ef845ca03f018480f501988da40621a5c4270695090e10c8242845b189c1164ff58b9a3fd27d3c1eb1f4d3e762e48f9c88b701cc22d415783da055a144c21d0511097e10d825e84bb086c12e44bd885212f2120c219048108f610c823c847f086411f425b8436096a22fc42708bd0c6610f83188477086411d420b83d6082a108c1eb042108260f58208888b1094222437580e20dd2451c66311453e460388f90a07b087481e4f8980da3e227d0c3f31f413dee2128f7aa12b13642225093876e0ecc1bc50918a1a157a3b0c1350ec1423e0ca80208577042c01042b5856a0eb415d508d890a3dc221ac4710869422e09a9016a11300cc21a508782ea005c070508580d2420e32f8f7089bb18e426e508186023c0c1814f0987de3c2283fc153036d1f3e40287ce86bb0d741de437f807a12641bf4f67800e04721bac21b06ea3d9a83ec75f104541ee1b38390a0f3086c1b3866504b9098610d826104be0d741685031843640c2801c663200510d620e8621086941de78e83fca0d3107c834507580ea3d7a839c41d0869094610a8250a07b1a2481e507186ca0e42837c65d205941b609380869e9b086c7a6506b804a071404450698a6e114a7a6c3651e9940c63329030a0cf205c0445065829607040c9506383b2418a28dc51b0b69228e21380730aba117a43ac779114621d20edc1db20c700e405150618b9a17ca82fc4630cf91ffe45387ff074d3f0e3198fc2a0bb181433c50358cae40d2251c4a30cf9416e361860d0e25114632584e908a1416630686c2a0af086c7a650558c623f02829c67920a317f4361504f8b5e16ac2af5035a06a1c4a826c033029610d40c988150f2b22843ca44dd884a010c26e504b88160c0a824c6df0779411e0a581929f130b5c7c450458c12182c0105043857a047226ec4dd088941062ab81b6a07f17443a7503d85a60a7405a8288a033015480c503b8db60ef21b9c36d06e60ef2435c8a310d617e2449c64f083e223c29f88270e0e2164449488d914222327ffc65909063ffa81cc4970cf940de0578131023940d62ff8678a06718bc33c408d8d0a1aba045c3f7077900060458001011940c61b38260a05f10740148434a05b1a143614de183a23782815c6570cf140a63179020a04f1e9c3d94fc9850e0ef240bcfc9102d4096014900ea04718c4810c65b0cf1407e10a865304a13e4632d8f90a03b086c130501b87f217543a65019883e193c29a8452a02f077c052501587f2)) (q (ReplayFast.packedGroup 6 0x339c0a1925119a63192822cc69190e135c0f781eb24c619f433c84970c0a411493086af05e60aac0918142a4c7135c633924191224902634c4d70c5e18ec66b4c6798d2319c63b52618b66036c2704cdd8e220e0266bccd718c9321e643926119ba18ec15390ef196209a464b8c9d2062488465e87151971337666e9260990f4984002906b19b93216643826b1909324e33082d920593246649826b1921498626b8c6499bb43bc66bcc9504d632c2662ccdd04d6331a634cc6919ae09946644c6984d209ac6624c6798d2099c6334ceb99f211a4675525f83de07ac16b8118a4bb0aac07042af8c760abc11f44d7993a135c0ef925d24be40c48148faaa4bf497426b925f0cfa02648229032a4bb135c049806724ba497e64c925924b6325292ec62f214e3cfc1da85ad0ea1496e01d906a89af135c64c8039007a32a409f80a5093e16c42955259992e099c65844d789ae32a284ec65d0d85135e26b813f1931135e26b85b1014a127c84e852aa0d70a9c8da4817902e41aa882c63f2209258e06289629def3bdc7d852578c5a00d43dfc7bf1f61494616b9250a4ab0994043525380e20d9412d525183de07ac036812299a733fc1348cd2a49f0f142dc8ffaa49b3e74925cee70801439e03a90e69a0f1f644064ccd999a09ac6835249876a16b43a74c6d98da31da892c1c30a6e449226bc639007a125426b5247994a3282922c60f0c0213e43575243894219f2450c65b114149062d683b520621d4291fc6570ea141763178ce7a0ba1aba670c00d0c3131be231908318da11dc23a846f19c131b6637846718d93396638847519c9020e3bc808299c3339c9168ce0a47b011c7fc523b80aa114a7e6c6851f9942760f685b1213a05d291cc63909ad48de30286aea46b08cc15852338c72124426bc4d7088948c63bb8086a08b07b40f79044a1e318bc878522ba45608b2917c63f244148b62439082994b32942338cb0a4571f143be8000a45317ac27f51df8b86477a913c533069a411e02881bf208d48961ef8400a44706040fe4fa987aa3ea2887c66700ea443a910c33b0479487e06781f6a27b16dc06781f7227a482290ec6390c6e14a290dc3db06a6486620092178ff6202a90ac68b0b69484e2dc9154a423069c0d58020a41f14342b4520d8a1a160c295520b850a0baa904c5b7232d481e37786f50c31481603e812ca4070fc42e981ad0419480625784a70cb23d828ffc5b923b947f61f8819b041147ee2e9819d041547e627691f78ede211a8fac5d3033a08328f9c3f1035208228f8c5b923ba47be41e85dca3db17048f5c5b923ba47a641e85dea3cf03d410091e58f6217828f1c5e102521e363c68866a3c3020409651df84020a663d885dc852b0a641cc8294a3bb0f2c06281f6a3b714142734ebd9d7a35242348ec0a3b30e4c1bd4fcb9f9609428ebc3c323310bb62e8874c85d30bb41d982e8a3831c448e051d58df61d328e9c3f30e2547461fb874ea39f0f0c1ff51cd8b9a1d4c2f951cb8cca09728e4c3d107da1d5420b5177844619cc7a1840f1cd11d5e3ab83d10e6e46148bb83d10eb244aa8e3c3d10e714716036825aa38709d412382c8a383068c1bd51bf8ce63a928dec3ed23771d5420a51b98eaa1cda8dbc3c704460ca28dac63b047d1fa616687e909e1466e1f4919aa3671d6439c51ada35a0b328d8c07104b546be31d823ca35b1ee43f351ab899216742ec51a984460a4c8d3c3a30649469637d8722a3470c1c19251a19dea0b328cfc23d0c7e18ec39d519d87a21d548a8519b85ea3cd28ccc275052d465e25984c8a32b094c7f44eb38ece214a73fc34d048e39fc8be8eb2a327176444ec83f113945ee1eb85cd0ea60fcc39c874d0e9e1a8c8bd518f81b2463a8c8c27f05e60fdc175518f81a600828c6c76f09e1462e3828f20a31312cc26251878ce61c8a8c2c5cd23071d4c2f8518187c6171c0c7870504060d5c8bfc7fb0f6945f6330825ca2f7197420d41578a22055a73dc2651cf5227e408889ea2f318ec12051778b0e3d741f685cd0e9a19747bb51758ce61b428b9c72b056545c644186cea2df0f3c178914ea2db14342b0516b848e0d528b4c4b309e1459e0b88344a2cb19cc38f516380da00828b0c0dd056d457e7b684f0a2bb173c77c43a7860e091c1d387e50591456e1e89150a28b0fd48a251598ade17828abc66308b145560b081f4a2a71d5c20b515185ea453e1f48416a29b14642da514b8892151a8a4c18506ad451e41b84f0a283172c8a051458226224a8a1c58d0be145062c085f0a27f196c12e47e98fd2210289ec8350f5544ee31f823ca27312f42da5137885a131289ac04711353b861f383831dc144ce022823aa2631dbc276512f8c6a08f2896c0731ee544ae1f38387082944a609491278f121eda892c05308da194c044882108a5073e0e78fe6a247284c50481051405448601d823e9de701ac779511f8ca6093a000c0890242000288ec7e10599446e16687e5074d44662e6874ca0cf01bc8415059a0ce403a21ac02520d6205c21a488f80da223a303c60720b1445e012847320e544563208049047d3d267a48544a1fb011487e51138db60c62888c6351f81443e32080492191443612f8f092039442e14d91098d1a0a22883c029011141b6011804f20d90cfe022833f21b5441619d8240a207) (ReplayFast.packedGroup 6 0x4c6e10f92caa6330a0c1de52c1a58204aa847c199211d018e03180a0a62f1124711531587f203b484a5313832a055a988c17720194c3e08f8d6ca61b3b9c0ff52fd8fee3bd412392fca6170f94100530983da0c4478152d7822e4b5a983c23302da0d1a982c0f518994c0e07983e524cd4b96680819b25ca097a980c7d90f554bfe0768f16a5fb45ac1d182c6a5f7337c61a52f999be2fe297bcef1015e4a5a97ac5d51df14bce77880b5252d49865ab8c5f0b924982978c5c91f3d4bbe41a9196a5db0f7c9258f5ea4c32d5c9308c5ea5d72c649308bcaa5d30f741ef8b26865f0f4c1db832f0561360617f8d80a5cf12ec94b52e580da3c5a131c26300da4252971cb270d762d6a828c5fb20a14b860c281c8a5bf0ef414186c2a5bb0edc1d683bb1cdd4b6e57f818f15314b661db83ad06854b5e08a8020a5ab08340aa81b6a5a72b8c61d818116814b465e580f516314b3e18986e2808b0d0c1a28045047d4b364b4896d0c314b2e1888020a5930fdc35f86c11bd60b747788c9d258e27e449a80f51add45c68b8880ca58f0f4c7818f2f06261862962c439247214a28d6cf9d07ca46b2961c6e5069149be387926ea5831dc440752bf85ce4ad417552bd897212ec14452bb850a0bba95cc3f70e1e1c2c7374ddf9c5e372c1338dde9cdf3cbc73783bca56f0f7c1ed8b40a19f010486752ab87ba4aaa930c3df24c14ad6036901ca5673c7420252b19ada2dfc5f78c2b238a4abe1238dd6a55b09cc15c52ab87b62f92954c01b02394a9e18983bca54b17fc2fd8712a54748ac1a452a1823e4a6c6bf529f96da2e347ce8b06a4f30f4c93c529ba5362ff407a8b26a53b337c5c4529b81e603dc5ad5299a4963e7a94bc20d1de201ac08e50e587a60cac8725295802e06da949c5031c714a4626d8502a51f018c78b528d8f46212a945c4db1be14a266248503018e37c41558d56a50f019c12d5285a2ea2e22785c27f07a6326478582b0a5070bfc6ff5281816a0a2293fc0f50b92080293ed01b213a03aa93dc4390b1e14c293cc2b324ef0cac1de52758d6249ce2ea83f90ea149c63608618a4df1c2c30c526d8b521d42935c50f0a5149a614190f8a4cf171c10052658d621b32931c6bf21f1498607a8200a4bf2044201525d87e20ef2862c041218949460c792418b8e07fa91cc5af09bd48ae1db82b8a4470cbc15c5221856a0ae413f8300a3cf0c141a25127a19a449a1adc46706b5334e0188cd2a27b17048f350f5879644f2672c02d245531be6378ce4886b11c421a405980b243d290fc3eb1e8d321e3158c86a3830fcc8e051f98b8e488a8aac3c922a900060118000a08711dc82150bd827242f2865c0352195427e0a9909e914b15e445246838e521a0a186c217061946f61e59072a20301b48804cd1827a334287dc03521f5447e030911ea3670f448de502588e64092807c033201d073e03281cea007109c801486380be218a8b1c3eb1125215e0f5885682a30ccc0a8514387a246ca442c0751109090e0248242a24f1754075901b1df2197438950cd87d647d285cc5b70bbd41ce2dd921ea0bb173c8a150458b720f242bd85dd107a484a818cf7b09ba0ac280cc3d502e21bdc1a24cdf8b76337a7f9c5bf1faf16e42ee4da99b5207fa7bfc201224e04aa7afc5c7030207fa7a3c2f7082d34267ca85de9a03066c1f8837699ff0b9c17580af22c533e60638c3c99cf1ab439c4cdf818e07da269c4d30b690d6e014862106b6336e04487791e9e41ca1adc645005218842bb8f9320e50d661ad839d06b1336639387290eb9335e8fc854299a70c840b2415182a2444a666c0532171332601a862d20e533162be857b0aee316a648cc7d024e3202643c321045d321614587c698f318b463c4c7f8c5a00d463f49d783da07bc4eb89d9004131e601a8c7898ff403c19090cc927707b40f789391276008263dc0151fad31e62198f471f6131de2499238876b16b41da8ff298e718842194c6b88fe48e2633c65f0d85135e26b8c98855f010415744d7996a135c317902b0b5a0ed466944d7996a03a426b8c6b18ce18ec153922118f631fc63b8c730e3631e263fccb104d2325a63dccb518ce31ac83580052481319e26b8c6509ae319c6438cd7000a01b46428c91024a049c63d8c7e992303a463584d718ce33146488c871a02335c03a8cf908da01b46428cc9004e070c8708c931999335e0748c6b09ae319c6628c91190e33240138d01038601442d685b1206234242b18cd719b21ddc042846308da221467c4cd99f6a40647af8cf899af135c6338c87024a497c642812718fe33fc668c2ab09b6039a662c1ed0b5a16c40f5807106ea0d947a6855f0375321e1358c9498d7135c6438cc518d5321e31d906b054e011411e83af07720d143958cde81d3321c66d84d70b5a0ed40748cd118e2335a669d0a70ea133461d7863b054e4884850873698f707bc92e40e98b5a0ed40748c718c5e429c634d02b0ea103a607482ab18d200148358c8709ae334c63340e998d200148358c8709ae03a46388dcb04d633fa074c0e918d200148358c8709ae16cc1dd83b50c5e429c33e8679092e196c270813105de0bec2078c7b19a2099466c40e998d200148358c8709ae07bc0748cd320ba319a669c06d028531a664384d703da07bc634904520d60a9c0208f7f24c2))) (q (q (ReplayFast.packedGroup 6 0x1407253c580360034070532b87aa4caa77fceff02514efe84c83f5277e105a9e1c12501ce4e4c9c853c189ca16bc29753bf85ba03aa9dec5051c094eee9d2803b06814dfe1818df09eff00e41c4937f1efd4ee69cf8c4ca6b74d6c57e53b78c6a18c41a34f7f96322ecc7b28f7f17954ed62e48f7f81ea3dfa9d9c18502fe2d72306c60d0c0a1c4a77fc78510de3d4c77f53b18b0614349d7c4390a554eb68e8874b0ba24eae3328712a753087410d82e6a74f17443a853a586824bec11f53a38a1a160c9d0c4390a514e7e07a912920554e7638a8354a73706a40d28020a73334d485ac07105c940ae1f1927e9a6b0bac17286612039344e1ea803920560494689838305f232641c2830f07e60ef469a8d5327261bdc39d86a125020a246b68007001e049c04e8d149a6b00e481581251a260e0c17c83d5061e32641f983bd216a4caa689d02b1a2634d41c84d1387aa00e4092875507da0bf420b4d119a42344c1338d10a72f001408e539581ce354c9c9c0c5018e2f1a884c0b522114e466a9840f1abd4dc69b88037001e03829bfcabb00fa2d929b3cae300fa2dd269ac039024a053417c8d349a0f341c8e753658e721a849c351498e0a4522998c7b5260f1e740e449e793ce27ac01052fb868218fc1a2525d861e4972964c2751cc54ac635d8bca808b0d0c31d80449d6709341258eb2a51701ac0d8528980fa073291fc5d3042146b62e28f53108613c42d08544a05746cc092803925f53f967f280051fd940a638992729cf7174c0d682109cc71aec8d64e5d87ca3b9477a8201059a16f49b24da9a53604a26a8d2810779342e68b8dd904d23822446c5d51e211f0632a923e8a0f03dc09443338d8a3832195c5c71b5100e66968125066600e472e86930d5a0a9c155830126623c241c88125029a2dfc6248673018e353c6ab8d590a0e12848148d0b04ca354201cc0390f820ccc6968c99214500e672e86ad0d5234b464c87c106660f4c145831b024a398c6fd8391061e0fcc1de832b054237141a48d530c5600b411887bd111a39ec01c928a9cf70d34873907906ca40846f78dfd1b5637d4322853f0daa1c1a01ccdc51bae3ecc132902b1a2a0e0401c90c29cc739743958dfe9cbb0f4c99547c19a5a04940a687c10d5a4a223e0cd2d029a0ccc1c287c11a6b2fbc9bf92b09a5334a47318e7b1a6934a6694826904d639723e0c27f26ed0cce9b38c9d07a60a2c18d9307097e339c79486ad0dea382c1fb8f0306620ccc6e38d8f0c4e00c411887c110ee1a7c3408e0d0e864b227bfc3e31efd4d9e6f58d2d26cd4e3e1338dd8a71b095c177538b8a0637c29c4c19f23294e1e80d80eb0baa19748f053858eaa45ba9bbc3d305660cec39d4d2d8eaa3ea2195c3d306564dda694cd2904ce34b29c1c3eb08294e0606381f2a6ff03dc626537d81ea04aa9bdc6931e6d4de62338d44a51f0c3c1bb406580ca4a3a9bbc29f07794dd603e8c64a6e708340358ef09bf3375c6b682c51bf14dc601b809c98d33f04634536f848e39da9b4cdd504ce09947258d270cfa128471c5095a12a406c9b485d500d608329b4c0eb0cba4da232bc6791f82195c3a5536d8ce21b3a9b5c7f70f494da68168fe0a6cf049418053658d621d3a9b1c065036d4d868be91cb0e954d7e17582e50cc2019c80e535d80720d1a963c3f7258d4d6e03e8b8ca6b30fd4781535780fe15f40e65355a4fe2e329a9c15926954d4616383a306a54d3e3888750a5430494950534d900e10129a5c0bb03e14d2683b81f08d2316cc348522b87a648ac1a053478d8235a2963c6c10d7e4b1a9a2c693052d4ce693f80f52251475e33887249a0f341c8eb533189ae31f4945c0c7171105360a6838525164cc41c29338a67f0c0c6f542df87de07ac0cd8d01077a0b7c78b5331993a3c22945d28b02994bae83b8cdea5cb409c66f528b870a4cc2942c3f324c30e14187819b1a020dec33292e4a3c33c4420d414d829a478409292610606101440487a7078a337c94280e7178e03146a95285880a20241e2880d11061f5c4038ee5250a0f5499592eb018a4a2c6a9528582e20fdc1ea81eb0baa3cbc788933f077a09cc94253438dee0d22942c3d50dee1cec1a4869304420a4c8ba8b64a4c30fdc202880d110620243d388071dca0f1466f928524c24d0637b8f28a50b337c1ea81eb1e060cb479492850d261cea8f0d1e126734ce46f5533f87aa0fdc1db8313267a4afc35f8619240e1a9c39d533d87ee1b04173933b8cca49ca99cc12506054c1e09292f98a0638128f0cdeb07a61bdc0b89307068e41ac39d47c3817607da0a6c14d25562264406878910121e9c1e287c316da4be45ce80c503e2056495791e117e91f0e09282ff078a4aac44c88090fae0f5499d87c326722eca99dc3d516ca4ce60628275052e1a4c99552fb85fe37aa957c6f724f5098e1fc85d504c5053609293310602101440487a7100e4aac0de83c519be05345c492f925f61f0e33992af227e37d20a6cc9b07a60a2c18d8f290d5a0cec19e82b31bee37146c682730c4e00c43ff8231029a1f0a99bc0c71db14cd613e86b505994cce0798eeca66304941808deaa65f0ecc15c532d878a337a995c6f70e754ca635893278df649ca992c1d704194c8e1ef927ea64319c4368531f901a0ff2975cb191eca4baa98ec5af09c9) (ReplayFast.packedGroup 6 0x4ebaa0dc2671a9150662e9900aa82f088c6ea5415a27646bc39a541384463712a08c6e50649503e1e083269e4305dc79053f98c8e193436453018df61c82973c8430a854a76182911a9e7716ac9734f1b84ea0f1c3b24ce78fde0c9a18fc7d70eca0c7c14942cfa7f22dfc1678b07078a4c023b8c3d719cd0b3e9fc8b7f00722dc479d877103d60f141fb827f080a0f5c40483bd0f4e1fbc182929d1e361ab479480bb0dca0b3aa06d2b322a9502e36d9270a42f0c1c1ed937f242e0d52972d2e524fd4a7e1eb83bc9e774fe401c8b7116da2dfc1e483dd1e76100c94f88069e774fe45bf8b6d07ba00e45b883c90ee2049420188090f4e1fbc94e83d71e75502605b93fb89ca4fec27154078b92317a956c2212559501679486ad0e7a1c349348f9aa80703cc64054018032004c08c53ff8d7219b43674f3b8baa0fe479d9098a70f1a8c354926e9fc30fe40f58f2f270e1ce279dc6ad1e521b949b981eb25e63cec7f053fd802e004408e48798f9e21e29fdc4390a094fe63b88039079e4fe413f82f10eaa339c5b88b8d17120f242dd80c719be1eac41a91970d264fc29fcc771079e00e43aa8ce727f22dc45c483c90b76031c0fb929f0f494fe63b883cf07da07ac7978755238e4e1e3519386a5c315dc970517f879205848bf9154a7ef1c4480653f58dc2145418c53f387ae1ab424b8f28a7e3125c39a53ef9b1e40247fc521b860e486a9f4c5051c714f96309801f06314f0e0a9820ca5d70f149754f13860e3c4a9cfd07722a94e4e01b80e28ee31dc45b253658d261b329aacfe51bfd1dc63b883cb16fe4d54583930187be100c9808806a6ab1dc45bf80c51e354d3e338871ea68b06040e4478b8f161012987c19b25fd4c1634e92efa5de1eaa980cee526a93c6e2028f1b21314b8e01c8b35273e307a958d3051695447607a91f89fcb03ac16e90989dff1a4c3c347718eaa1dc23c3c6e50e751dc63b88b07018a0f2c77f839f171a03d40948787238e1f5c9a24eff8ee22c1c062933917193bb634991c68ee31dc477680c507962e2494e85bb0d3a1eac41a919717193bb61e881eb07d21f5679793648ee31dc49808b19173a03cc01c8ba707921f543aa8bbd1eca3bb23eac771173a4c0458c80f3024a1f5417f930e9cbb00e45d383c927262f1c76c8cde8fab4ac41e887390d264f8479b87b68ee34c043b887d517de2c9c1ef8bfd24fe3b9472e47d58ee24c043ea4e5d900e473a3eac12505fe1f526d4c3f3269d1f560928c9b04ea00e40628d531fca35b40798b3516964ba49f28809239d1dc606283cb07a24c0401c8771166a2f6407982750eaa0fb472e93e70faa46623b8ceff260203141e583d10eaa44741cf93e7052e1f6c3b88da8a23b2c9c062911ca5371b9c37485f8a23b4ce45fe4effa6024a6c0628755223a0f949718eff16b5447694d827527d244743d986b125c637742de8200a6034f0c5ce9301177a0f749f781bd11324fc4403880d1796031c0618ef50f12220c07b86bb02564cd409086cf0d9a19c4337869f10ea02229f8d3c3173a4c045de83dd113220345e587890a0d4fbe5de83dd00722e9c55d8899100e20247a987a722aa16642ca8bcb27db03dc9f5c6bb09e1447613a93e922394f0e01c8b7116da4c0484c80ed278609d406293e90f0e04a29f4c0c50f4e4f942cd91dca7870f745bf4e7b87e239ea980c3d10eaa07ac1f58f2f26ca4f0c9f45073a3324c0483953e987d60f448dd53e78d261ce29f2c3cb0f4e1f5c3b281f127c70c7414853e19f3a2f2a9efc3e30fee3b941a981fb048a03b417253dda60e1ea2843c03f210d4f6e16e82fea7b314442878318a2130b8488453d78aee07229eac56b03911fd6075901b080e42723d0c7a10fe94f4e0ae81630ed14a7e772929ea79f0c541de53bf84fe3cb41598041277318d412042cf8572088419242cb859e0e7c1655395a75e16bc7d15219a4323c829c7c22105694dfe1ed8400a4a30f8c928535b8f4e07d275bc26b1d6d431e02490c6a2ff1ea43f883229eff063c2e3835722fe07fa789c3fd1e260c92689c1510779125e15b82b30082436a157c0190016038a0a6d38f1c1100e6689814d07de0c3c1ea8039024a3dfc1c1830319320ef4142937f1bfe1bdc6fd873b0d4e0abc24b935b1bf9125e38b87151be637d433e86790f8243bc24b85ab09c10abe07082af007e0d229bfc125029a3dfc01c838306064e529adc73f1e224ae27bfc039029a0c3c2a6c6f7008905366898f7f07ea0f540f5803926fe4efc2ea909910ae08349e78f11029a4ee49ad8405101a220c37b873b0d261a9c35093d31bf637c436884cf0e364b542a68df2a7a70fd40f58f2f05a60b741de92a724e60c4430c870d036d05369bf8039277e04940a6935b27a30c0c6a953cf807204949c99370a77f3dfc1ea8d130eaa4efa9bfd3cf024a00e407383d50dee1cec26d937ea79f049401c80e71a263dfc1fa83d503d63cbc3aa9364a7730e446aa53718a06355a9adc0c517793dfe9dc8f7f007204941c8933e9eff46cc9ad9391236603147bf535b80724ee48d9812526e202ec9ad8d15081e349a9dcc039279a05345de8b4b185603149dc53cd871246ca9e5c3c3052549c635f9270a6cf0f0c14b535ba6ce4d6c9cf8a9900fa2c1a022c3d5008a1cea9e4c2eb05ce01b47ee53c7801e)) (q (ReplayFast.packedGroup 6 0x33041b152378b8227621b1c5e51e210d761b1835ca0c717ec91b406780ce418a3dfc055004e1efa9b1c1d326c5459e2e785f09b5f1bdc8b3402f8c4a00ba29ac5351b5e14e471445358a6e14d46da4fbf82963efaa3ec9f5126204144c1547b8ce619c45c34433857a3332017c02f086551e609f80a4a8ef3da41c0502f8c4211d48174433898610ca883c475220d51d631a82a704793cce799852e9b87344413582691b8551ce1ef83c1060e0ff41a98806a8e305849ee81f0a8df0f7c2e18f98a59304149644e5f87de397aa36c5cf07d60832315c0310c5608c296fc3d31e064b7a92ac02724a9433e15290cea8d714cc7e9c6531fa551a66e38dd904ca345aa33d1450d8541de83b8ed4a8cb16bc29451efa3de07caa31c3d10e6951862bd85e0a8bf05fc1f18e869ddf1604777515387a2454a8b3c30f070a459aa2ec3f50baa4264106819525ad516e366888310c151662008f950bc1515e33884491c5e388c32c8458a1f31a8487c5455a8764562a29c6a70de61ceaa28c3c10801457e082915ea89f1d547d053a98b7e15bc2ee4e63820a398a749c3c903e93a46749847508de3a429c0c5bb27014abe0b892ae86b701541ad531382d24c4a931c28724c5321e0188c86a43f0f3c90f52138792484a844c03121110e9e1f083a69b7b01ac6de4cffa75233fa73fc2bd1cfd46a61e391a8a0fb017c83e42bb80d60aea43ec41d10f951261e294489d5b155475653918af64e42a26c3cb03ed512e8de8ba8a89341dc0fb539781e64e5aa23c3df1ebd511618986f10dc522661ef8898a61703cc9854ee98902164a756c07308bd3a5e77485de9d0b170c8f44d3b84d609947424d399a72119c69d4e939d2611a474b4ea99d5211a47565443878a3e62a20c5af0a5950fe1ea873aa87b1784a1dcf95080950e61898fdea86f163c2564fd9879a3f6295fc3b7061e4afaa1ac009062205ac9d24a0f8af2283a826c5112099283e2bd8a0ea84f0c4ca13525d83d64972a19c3c503ed50c61ea92070e7550be50c91bd144550b62e1877303f950ae2bc8c40a4ef46f458740db81b600821bbc30f07e60dda826c3112099448631d91208533170c14c81fca0f341e493b8390a8532fa466f8a46a84f1bc47ef414d829a371a451d27307f2228c1064ec78f4e46f275fc3e517d1351e75f8ec708de351a93bc3f30ea142960b6804a9dd31ec40ff4e878b860a640ff4e7187be3ba272fd26f0ea10cd619a92769a970c3c8524d31975247c452f4d2b9a9634ac133826b1a6134ae69582691cbd352e7388d4b04ca3a1aa12c3b7075a0d22699ce771a6609a47445423833a16242b0541f9e9e40ba965cf2f25960ef2a05c5c307be4f962ef87b104014ed62bc8b42a7670f6c1aa539787ca477a8b5c3e122d54e462b78ab8a6d315ec39152c1a5821012971c56f0af22e1296dc5bf0a814a560079294a5a7184c3048712a5a3409c928435387ca0d4a95cd1bd1e3a473a3eac3f90fa941ce067869d20e53d1e1f68f4686db05840c0857707ca0db2958cdc7225e38227a3c3cf1e8d36561118d94a5433bb426b4e678446399a945cf9b0e6d42562bb818106db4cc47af43539dca1fdc3ff81fb057e0d4a168c36d05a13f967f292d2a07f4f94a0546dba8021b6c30c4ce199c24a2a7f2d3b325b539a61b794249cbb0f6c90c42cf859e37fa6a7c007272d31ee0e9820c926b001c002811a8c7f18d432b436180760272167c12518f6384c16783011fca00e41c583f7126a09fc66083610e96396c35886c105b20b7435f8de91afe4ac4202880d1106353c6ea82a3077a18fc72c87150d9d353e13386ce86c30d9c1b08de9077a0a8c9b44c7b926a31ec14d82f1079e39746a783ed007233041de86df0632002412085fb0bfa1c4c84e903e9cbb24d463d829b1c260bc41e783ed19820ef41b08d4fa0364a82670c0170022046236ecf110db931ee49a8c7b05e24a8263dc2f1079e0fb409290948db731ec00d81188c7f086436d91050c7e33826a6c4ab0a0924d649a94228fab07ac3ea4cd18ba2474249ac3ed07a224d420b4cc787da0f4432b86310c5e1cd249ac935059e00e4a0f83d1198e2e9c58c8bb317964b441e4830720564ed472e87b301021fbc5e087370dca46041938439179a05649064cc787a200e41679415283e24d4663822319a203146a74cd187a200e4a0a873919a2372a663c039180e0314971493587da0f4420b82cf024a0bf449a8d4d198e25b26a6c3ed07a235347c7874d0d821afc2d687371e5e3e6a6a6c3d106c2471c39b86930c6e135c95c4cc7824a4f140629390926b049416782fd00720f44a0a941f07da331c7c7874d0d820b6435f82dd0b5a471c39b83791e5e18dc36d92cd24e224d49e2899f13f2031411180f51a99331ea0f83d10e1e331c4b6896925a2397439c86a10835331e387812505fa00e41f683d11cd21d3c35f8cc7133e266c20d4cc787da39a43a786bf0e1e0f441678223007250546638f2f23c139a68e383d10e6e18dc1f685ad1e5e00e4a0f8e69133e2cd460f926f01ea1a8443785bb183539a61f682cf238e0f4439b86370cae00e4a0a82230ce639a2a0fc3ed07a20494a0f8416a84b054ca105423824a0c0c6ff54218dbe0c623fdc30704ea0f8416687e30ff60d5a7bfc3e31efd507e7f282fca7bf05fc9ef541da7b2) (q (ReplayFast.packedGroup 6 0x49cc2ea89928c27182430786130c021b6c04f84271caa38ac4658d7e91ff027c1f6874f11fe25f61f6874a92531d5471c491f8af61772486c01b002a047404f84271d8a3b3c4658d8691a3027c7ae48cb89d224a44be80f31195231e73b82671d111d5e820820c88270f3420943a7a936484a152c1132915027e46888c7013e51fc1d78738813f223446888c7013e0a941d3856b014e1d5c4b089f912191d5e2f0885d0f4e1094491891f1f563884a408756924710a42128923079616e463c81f693af0f7c8e748d1918e027c15283a70e86234248fc5e110ba1e9c8de891e924725848de89c091a322347888cb511a21d4c053892312c21a744e04923923e27e434e890c923f27e449148d1911a10a42128fab09be17ac0538d430eae26ea463c3a7054a183c30086af111a231c05386930ad641ca463c3a70c12109c00a800d084a006ca3f91cd193243c485e84f7248e32044eb9489118d1d5e4fc891e813f027c3aa860f0c12456c361409f854a183c3008429084a4f1446885cd228651fc3ab86af1eb6027a468c6b1074e15ac0538c6f0eaa3bb204fc015001a4f14468809f18da32444634fab801a10a4212801b09be139427c80e09f2f17442c942a5854a3e5c6f842a5854a183c3048faa9f2f0a9430786091f2e3eae17986c29f2f0a947cb8c990c1e182436183f7014e0e9c2b583d71f561a4c839c6b118dd3eae13f86090c02005400682b7056604cc86482e49f2f0d8c1d34d398852109466f81f7138231e605d84e4854b0a941d38c790bae140c6548d391c713b1e3aa877098f30d8c05342a5897e0a2c1d38429084a1ab43b884df09ca1d4c3a185051e22118c24e8ca1196219cc64c8c79054a3252675c0c71aad31bea2d85e0930f183c30086af2656261a636c4630c1218042138015084a3c4433b8c6f19d631b2754c429084a10ac28d914d0a5d350e3048601084e109433b92469a7f0f2c83949f18ade3b224eec69d21e923462148425278a13821d3c6090c020e9c33b8d3f1e2246140538e250ba21d0c4ee84a58ade39021d3c3a7094a13e430786090d86350c16e9099230a029c7548f110ba21d0c7208d7f0ade23444f880f512593aa630486010cf234fa6a1d4a9094a128469f8f110e8637fa69fccc10e7a3eaa69cc7431e210e9e25283a7230a140c27f94a9027e37ca1d3d1850c12129427f8601294604de8c28503014e109c00f8015085634e409b83a7213217442af85610e2206c2252c6090c0238b425286771c5e38e438c873d1c6d27668c280a71c4a16f42e085c30b7e520c4ec4d398a06026c27f4ccf822642624d6c5b911ad244ea4a89ad0302244a46fc8ef2816237a4fcc5b913d70f14a3749e788de350a4f0d1ad10b617624eac83510c126d61ef8f96933f3b1c42e49939df252c2446c1eb1119261e4c991bd12b125b67a989558d6213c2483c5b910dd23fe2e892d291af176c41e92128cf705840e444178f6251821d3c57b0ade23fa12fcd391d5234fa053c67b0c1e182430084290c26109405389d5078a097c46b840510121e9c0f88cdf017603144f584e50d5a4b3212fc0a713aa0f1433d860f0c12180400f8015001a184c00d84051012097c3d392cd03ea52ac2dd89e684bf029c4ea83c50cf610a42128809101a1e9c44181f1237a02ec4f584e5290e1a4c99089e0814f0e9c05384171a5a097c30086090cf6255433c86731b35097e3008609003e0054006817503b22554120825f0cf234a21d3c0a7081e102c20b89871a5a267c1e4867b0c1e182430083a6814f1d5430086090c1e029c1e88417130e34b44cf83c90cf60e9e00f800d059e27e436188d70d760bdc4aa824112da088c13a8ccf1b2e0e9c0ba912b1369029e3aa80a6882f1d541f4890707a2105a483c2f5059e235a33dc67b120e05640b094a7133d104e1c18412a96717442b45041803e00541b49040a96318243098713295f0fe48fa4ea787aa0d1269ccd3908de11d475354a7884a10ac37b852e94031b94980467ba94e2804a58867b0b1e278233dc67b084e1094a57467b8c12180404d89e112aa19ec33a8e08a963529c2c781df0c121804213842513c2255433d86751c36389ca48c4691a412806a5388d71402077c2c789550c1218044f0867b010219d46904a01a94e109c701858f0b0a2784a488a00a95f345c70084691c053dfe18387051efd52b63aa82cea95710a421286ad01ba1392a54c6090c02528e2138425294552963048601084e1094a5254238ba6508aa53c1592941529604d94a38cf212aaa50c425085614aaa4fcf1d03e952062138e2b2902119c725549da37a526e41e85e0a93345a47a987a4a92f19ac2554f81823a42627a2c0c71abd046e08d8f8099233d146488c64918f13dc27d88c69c4b3894a4c846b292e1094a408e1aa933525c21384251c29525e712846508e2109ca408e269c4b109c71284630c12180433d84251c76119c70c549582fe061449654938ba216d2a48c44913f1523e212842b0a51523670c8e2508d2347a74bc5c307c63a5a7c9cf9318e5522e1fa8ef0a91303d448f548188c618243008676a6f311d49bc436386c632a4a408e38a90f10a421284f909c1520e213842b125227c42bd9482a90b1aec7935483a84623eaa40c5e71e2112962128427094a18243008678a8ff173478843638bd6) (ReplayFast.packedGroup 6 0x1c442e88fdf130e35a2846c97d2131248e37b90d285d70bac49182e4a0f700e453b40e3801e0014071441587d6173c9b9946d22c607ac1e891430eb2454c20a903d132541060c7870507c63bea80ed24b03fd405e18783850689401e2e785f29fc70f7495c4fdba932337a7e6c5c51f8b11242794fab850e43e27cdc1810ae23a1a104c3f5022608227cbcee71f391e363c6812a9f0715c42ee4f6388361d327aec10b00193d6e28a81a70ac53c4638687090c3110a62b88ff2814f09fc21482f305ca3cb405382b09def1a4c9954ef38a5a48f42944eed816e4262767c5d10e913b1699881fe9d5b1d4c1ea87369d533b947ce4e858b9a1d3420d874e855b457c7ce429f804e09940298ef704a1026614f82ad0779024e04c8093004139de057803f001939be95991dc8837197439c86850835397e2c691849c4b0e4c6f54e2182c24acc0f848af837e22ba706c6850cbe18626eec4e70486372a6a1c5cb212117ce27d85f29a73065c0cf80da84bb198416c835d04b904ce0998fe299ff352c3894cb58d0e02cc25e400d801a3bca64bc00d1cbd31e6006945c93b30034a1849cf801a4c6a4e4c00d25952706006928a937700349c349a7801a50124c8c00d2735263e006908e930f0034938497d801a4b5a4b0c00d258d25660068e6e9297003496e4945801a49ba496c00d19fd248e0068fcc923700349084913801a3d8a47dc00d240d23d6006918e91e700348bd42bb801a0aea477c00d1fb5237e0068f9a90b3003442c441b801a106a30cc00d0c3100860068020918b0f743f2931e902f01a48464465902e445a1bdc37b1a36119468c437b88e611b470a425ba15e0dec12d48af804e014404448ab90224dfa446c2f30141218e02992548eaf099c0298027199a49543e382bd024a3e0a36dc13b202d19de78d88088ccf199c756464b878a16e474281f68c2f0edc1d683408c27088c14a40db801a035406d460f9b5a345c0df8d8e814f003431d8fcc813f0024803401583d20d7c0f1400d802a219c408800c802b005404f85e1014d0036202800c8c1316e4213442b87be170c213c3c51f49005604f80a7002a2234213842b0ad618242b7892d0ba21584a508f1103a23272304c09f014e170c00685b90c1205648f48ed48c1315aca5046018b72177a212c1591da904de1c290d8803f2044768400d803e00542c7801f001a529400a411b822647f200fc11b1376389400a85850236273c08d89bb002a027c0538671111a246c712856b084a10ac7f985b910b62174430885f1dca1e9c441876d24a2269c00f83d71b5e263c74981590a5e1b94392401f82362584491801b8d261b42006c11b013e029c2dc800d111a246c2e185df10ba523ca5087a70dee0564749898e801b15ac08d88c5013e029c2f0885d0f4e47fc4b080150b721b6c48d800d0d5a34e41ca913d1391003608d88c5013e003400d80e31382031c9b84015826e007c00a85e0803f15ac00f800d2942523c37b8174802b005408d85b910ba1e9c8ee943b12c223bc909898f294e4cac0ac86ad2702270200ac11b002a231445583c5111a22bc4da94608bef50eca30442984fe0bcc17543638b9a1d2200ac015026f029c04fc3632309005630480150c0219dc2eb809f1c4a164c7128427084a491c2e88ea8813f046c00a89bb246e23cc2bd85b9208a17744c8885d0f4e184c76a4015802a027c27c813f093e04dc6f9409f8c12180433c809f084e38cc7118e2f1be204d46ba84e90ce6252a00ac429002a384c39f8c9d1e21005621484630c1e0d3404f8427003e0054212927307e61d442e881b31c2238047018d171b5a218c43688230bee507a307c09f003e005430792730361183e25480a70852183c27c809f24e6185c32589131b59192e213842b2965185e08d809f084e23d447d85b711be380c2748e0c8c1f10a470244a989fa4732214c427084a18243008679095212ac27c84fd08520054006864b1982349c725826b04d237546ff82611bd110a6053856b0bc221743d3811b07220fcc3ab86090c0219e41c9830f0636027c00f801508521d442d685d103660e0488689868853046c05383930c2e183c3048601085241ec39f86dd192e32c463294a704d2056476a89448eaf027c1fc92730baa1d5a325c463024a027c21384251caa38847158d270c9600a47e28e3909d235fc09c8dfe882703b46fc411b8eaa104c7a3811a921b4c949c148e58baa31b2468c07d0255046e08d9099013e046c0f5927311a2005495448d188260f3c04f8609002a09fc47283732039046e209809f002a006c08d88d091ff1bec3aa897c874f15ec1d348e587d20bc47a048d1882623443aa8ec70a062432465cde71ca60b146be48bb82fe3a5a45ac3832365104e46880a7119631e447285b913b221743d39213082622ec45a83cb03ea184e0ac94a68827234405388cb18f223942dc89d910ba1e9c90983d1013e007c00a91dd12b232d42d687550baa174447f897d0c2606cc2098383061e0b447f44cb5813e31b2472c8e5115647b447d4c7991a2029c46585b913b221743d38c7911ca484c696895898f3234405385b913b221743d383cb03ea0564a5083d1119624a4468809f0eaa1ce46ee92451f2d276646880a70bbe17842b589d898db1d546ee4993a13e0ef2465d1b30eaa0e1c47f46db813e))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc9d6490b87ba341a469c3b1257d23361e08e5c91830f0490d48a38baa228a45ec3d71fc122e62e88d691f563c4245bc5d11e221d32459c5d1115b0f441f687551ec631b2454d0131eba42623f4c3dd0b2a166427887e910820e6492f47ad9d52216a3b9c7531d091d1e1eb86ad22c1117610e821f07ae326422e83bc8e63348c132894088bb0fe46ff8df90436004c00c83f70e8a048c6b68413127110262dd9448869f0f7c157d24b24a1046602e83cf11820464157904b07ae0f5445c834f0ea6234c2dc940d080a22a440794af107e4ea4466434fa13203ac9ed8dfe855f01741e2821d043e086445683df080620241a782af1baa357c6618cc1077a0f5c1ea88b311720a341478e51063e1cc472c434f80ba22b43a989f911a5046602e83cf11820f1410d83d907ee0fe41f988b7280222f42018807069e1d4c08c434f87b237a46618d7f057e0b143ff8e55069e1d1c72d43cf87a20fb43aa8cc11e5d04663a281191a010d46183940e80bb0f3c10e840908ba0fd410f81eb077a0f5c02e83bf06a216e46c18773256607da3b9c5b9018a256c4b283db0b823e6222ec45d06a216e41e287730c9607dc3d3885d1dae24923b9c45d06a2087410c80bb018e03144fc890b124111761a883cf043a086448b85c323d6257c1eb845d0176031c4df82b888bb0f3c1a885c323d6257c1eb85b90bbe21743d3821f043207dc0f983c902b24d0c4c5440986a20f3c22e840912ea245c2dc848f8b861dcc738440988ba0d448a183dd06a2117424783cf024a450c20485b9043a086497589e30f5a248405d890b92160f5c4644409824a500410e821f0b8603cc9998c811ada35fc1df83bd08120bfa1a8c48f079e274420288071dca24ec49883df06a124ee24783cf13a210144068789209642641eb80ed1e5625a222ec12508b90f3e49d83cf024a002c00c80e107a20fa4797860b0c06086c10c8c9518fa42f433c9258879f0fa417883ce92770fb43aa83d11e5e049464194010016004c950893b2806242275cc3c520ed3a0e1e193329b8703dc4834d8392be47b44e2495b818a256a6b5c3c919bd25c610d8e831d72360c6df82c5121e05fc4b84ca58b9a1d3a648d3372659268e1e28e2092c719c47c0448f8b9a1d4c6dd860b0c2a123c1eb805d22821c4a446c38d1b1d123e2e687531b7646148e689a30c16002c30a8739246643c4247858123a5123e2e68013024a1844305800b043a087c1de848f0e9e32446508c7d0d8648b47fb8ca5111a258a641c1eb1b85268e0928753055d232635682b8881304ec3a2840902310d4693f89f482330f641d4821b002600641fb874107e604648a989a3119227444c189b111a6232c0798039190635ac4cd835128e523262e1910d1191268e10e82190d5a268c15c510d8b86087410c89f912ea39c48868ee50176216c15c90b9137f1ab44df51538026006408c821b121e245c49888cb080a20344078883107e178438c85e31249232646088c9225350ec85c510d9ce203cc89449a38176004c00c81190436278c4ba88c1122e27444d188cb01e616e474b83511ad5278e1e28403100e202477287a703ee16542dc893113064c2c469413b8c1610241d486030436087410c89e3057204ec3a983f922f619e4688503383ae0e424f1c3f9221a0bcc3a2840907b240cc8e689e312ea245c43489c493c70f142018807101e3b9441f915313c624c4492918f8b723b5a4f1cf9d13ea170c35690b913c540ce1fc8409027e1d4c819917b9282458e48489f912a1457e1e285bb03e9454e4c1914393f2243a886c2f3002600641fc8122a067182c10d8219206634422b6c56d1fe543e617d8deaa1eb05649ad50d38df63e02864c3d30571430e2bb87050e41412e0f5904aa17f16e47cc45ed8b9616042f64e6d843608741fa8e6ca15f03140f8489f8e42227c202504b87f23cba7d9c0c51c413e06200889f0e4539c62e1930a9bc70fb46f145ef89fa17ba6f1c21d043e0f446f14e6d82260b926fcc60b0c06086c10c86791f650f3e10e821f079e378e64c83bc9b870fac1e88f2e86f70deca464dbb8c22182c3a68dbb0e9134466e18d111bc609946e74df781ea04a26ebc6e5064d36ee1fb86c2855f002c00c80e10ee20aba6dccdbb1b7239b2680c2ff043637e445b495787924e7a22ec01300323e0217cc3f31e5d017602e845d024a002c00c80e11aa9017622e8125069a340463e82f900ba255c18142f988ba340463e82f9024a182c3018615043e24e41f7895907a24f42680c1250016006407042f988ba04940058019057a038463e8d5312ae0be222ec45d2179238e738840490fb37dc1478dc4891f3264797445d818a0494005801308ba123c48590c910fa0274471807d18ca255c4af90af0725255e1f3840b1e5d21f61c2838712ae257c1ef83c107fa201c772927f12c9123e092821b0016004c10f8219091e51a4680809c891f0fc40f5812520963cba22ec125069a37ac02ec21b1bae08646e2821b1f66002c00982651a2a430c22e80a1013a123c85f8dab1be6118c0ec8def1bda017429b8d8d0c5a21f2864c1250436002c0098219029a51a405084a11c0942be1fd90af024a002c009809d219142be10d821900f201f4a348385215d43261818d14a17b031449b50af818a238a7c7c9451f1d42463868ecea11f) (ReplayFast.packedGroup 6 0x1b94298405986fe15ac70880a11bce012402c82651ba637f487e9475067614c202cc37f1c2202846f380530092387c02c8dd321fa364c23286291cae0ceca3a8dfc80b302846f38e530c9a0dfc70880530092387c0148cbd0c5a37f42328d931c6e03946ae80591afa43b481e81391c5244946da81d100d60a2c7d887bd1f6a0972035c06b05fa0c0c15e82db0816093c1de87cd213e209ca3540e5855600fc879813d09b60bf409983e9257603921bfce3f21de38da12ecfd30a6636f2109c7c5103a430487d4127824a1412050ce111c6e049c6e9825d048234941098d931f2202848118db51036395c0a5879319a5049e6fe837f048234947c490cf1afa049c6ae437f9c6e09741208d250092387c1098d93006637f47c48d7d009e0d943bc8f4f01410d9682f808484bb090469282131b2606fc7088f911b6909069218e36842738dc120825d093a12241098e3e84bb3cac1208533110a084e10985348483384487e8dd31c6e090469284a100cd09060248e1f006a3e446da80510142206c40f884f0efe43bc8118e3f08e6070c042857f024a175c6fe8e5b214208b679485028143012470f90ef204638fc8128e56809300c40248e490142349424d8dfd1c6e51e40ec8e10814300c40248e490142374c87e8e10814301247248eb30092392405082650cb6379a050c031009239242928e3f08da02846f3822d1b6a070c1208f5b1af909067c48dfc845b02846f380491c92084e7c88e10814300c40248e490a4a38fc23680a1004e011c65e91250ca636d471b90ff18ee13346ae8e4f1fde189c116828f19ca1ef414f87bf037a1f241a68125024e447c6be82bd040e3382050c031009239243198047088a124c71b4075912237f2024c0310a4e395c024805f8e3638fa024c525006338446fe8f2f1c9200c432280e11c5100c602f8dfd1e5e39246c98cbd0142379c1098d25006200946e980490c8243a48878261218a08fc714806d00e2357414d846f1afa36d412e8127037e3d72018c05f092a37f40508de700be084c69280751122394c7978e4904d600c46ae84dd1d0901d67978e4904d6364c02f807500e238a46da846f115e1de47bc845e842700f424c81df1ce500c602f84591bfa02846f3805f1e5e39246c98c870f7a1e54018824108c611bc7148f4d20ae22149138db48063364c64387c50efa084c0508de71bfa00c469288af0002396c6da81bd081e41c2050c2150142374c7978e4904ce0d940188d2500be0dfc22c4495892238da1bfcf2f1c92099c6c9805f190e1f143be8863024a38dc24890dd1cb500c66c9803100be37f401e84990a46422c0ef837f01461b6c4a38e571afa36d40268d5d190e02ac7df43658142374c02f8dfd06ca09061208d2486cb118c7978e4904ce091402f8dfd00a611bc7148e3706ca001c002922d092a1ef43e4824f057a43ac465449580be364c22fcc8708b3148c72b436580be37f465e8c6b1c9e0d94145828f1aba219426c813d0bf64f1c268910308bd0d966358e4f1e5e39241338d930062017c65e87c70f7a1f2412782bd06ca1b1472943658cbe1b0c22c85fd0a9e36ba120c4630153077ca3c8e36814337f40248641047e32f412090e520d6393c7978e491cb61b143a28e5280bf3cbc7248e3f1c2202a47978e491bfa02847148e1101c238fc02f8d251b26009465f862304d60d946f38053208642243bc877702ee3de43e481e3045e094418d834d071a103c72d43659e5e392402f8d2504d602847148e111b2638fc0e284771e9a078c7898aa081c3191c3218de71ca601d444840a19c223cbc7248d931c7e017c6928dfd014202a66e98049220a3d8a050c0550c8a111c0e28477004a32fc311826b01121de43bb8e5b1ef23ed4207822f247641a418d85352112379c1b2838a80bf38fc6fe8f2f1c92364c01e8f811ba6188c7e380a11c5219147088e5b092a103c411882510523de43cb87cf0f22017c6da81d320e20e446f3834d04ce407a02fc0310426052c02f853720ca41f41a680a907220e2c04d831b04620a2c05f80e11ab91e4671f8f811ba63f1c0508e291bfa3cbc7248e11092a20943cb88230f22396c2078d93006200f48688db50a6a15940a5805f038241946208b8502ca099c66044959e5e3924322803d20d236d424a90d09fc33da46f340a19bfa00f424280a09f8f00f46fe8f2f1c92118c2358e29014338dc034813f01413e067978e491c7e384420c8f638e36395a754cea91cb5125624a8e369ebb43847294f5b9c6e18cc87f84931f5e35748718e528cb7196c8008e369e5f38dc249867c9e5743bc71f448b9c6e122c7294f1388fe38da759cfff1c513aa63958e569d0b1b147274e5da6a64eba72cc0051ee5255607689549cab18c431787329b5f11146c1c4cd1f8d336e0148cda9a8700a423990589a0f002400281b684a7484c41e8428814f0fbc13f82e504a60f5c05388f503da4f3a053c3d707de09fc64c8f87014d32062e88c809a030fbc1db831705d533061e0921692770f0449d4cb587c24bf2491c585124532561e092ec990707ac9ac4c8183464fda63ec5811a85278e2e98f5a92970f546d7462b864218aa1d9c3b3129526fe26a8cb48d4b1a94934448b8916421218fc3c7063d269e10a8eb293174dcc96a4965843e40fa4adc9a70ee124ee1ed8f129243)) (q (ReplayFast.packedGroup 6 0x643a981db12a100660058dfe802704d484c400b879e002c4e281190c22182c10d82190026245c84c8ccf026a1b0c4ba86bb1ba21cc46f24013803a07e400589c50c22182c00980190d8625d40918868803b002c4e281190c16180c17983f71282257c339801d13a21d4c33c8108803b0f2c08c821b043a08642dc8ed710ba21843d3888303ee1b44367828f0d62372c09c82ee8017002c0a7801d01c20f142fb88db03b716e4a3741d38d7604143f4940a82773e7c7738ed081c30464308860b043a004c10f8019120627d449880e10d86048c4c1947d0d764b246448d89027625a2070c9f50b920f7c08c86110c16180c10d8615043e0bcc1fb92cd07864bb480e89fd02ee05fc66e89b0803b0464308860b0c061d4c00e86c305e619e41e2810911c224dc48492ed07be4ae44a6894909f617b200ec5cd0ea636ec37d83b500ea3fd407082f9080a201c77287f703a600744738f9d11b500761da8ff505f21d4c009801d0362006403a8123072225c20e9c013003a06c447b892512f626a40bf835903f60b146e0400b829e0464308860b2096074c00594671fe9074e82583d503a623dc4ca85b92819074e82583d5077e17040ed81d30b723e64a0683dd12dd074e47383dd217d002e82583d5029e002c00e817507f2087410f81eb253e0efc08c86110c16180c30a890313ea4b344cd8e2102c21014407883f199e412c308860b04321b0c0e980eb0d761cbc6d3828f1b2d076e6678118829f053c72f81190c16180c10d821922c619e40ed813f1a21076e30586030436086433c8dde83a7260c8c7897a829f0464308860b0c2a405466794af03361b0c814413b82764a7a093c3c1069d042610d82191baa039672582671bd103861ee83df121d02a61e98d4a814320cc44086cc80eb0fdc652406b901615ac98340698a1a16042b1406787ea4a7a02fd17d23961d2202cc233139d01261b8836b077900fe0a580570eb500d602b80ab021100be70880591c92012470f802f08ea349471b84711c7e118c0ef94791bf900be71b8dfd0092387c0338d250052017c65e802f1c52015401a8089010e06f40928e5b1c22103c850839321460c0201ac0591c9201240338e1f1a4a00d43bc402f8092387c0338d2500b2392401787cb006b3d3c817402f806a121c71f80591c92017c0338d250e36395c6fe803f1afa04e4037802f00d2357400081bd038607147088db51b260cf47a68de7199a0af408e80071ff101a66fe80671a4a01647249101206e10cc6f3402f9bfa012470f80591c921de47a78e5b0e56393c01786c51aba42ec729403f806a121c71f80591c92012470f80671a4a40bc0338d2500be016472480491c3e013c21a8d930e36395c6fe881f0efe0b5483691071aba070c01f8e111b6a396c8828f4d081e374c3ab8de680cf37f471b805f006a016472480491c3e127c09f8e3f0e36384472b8e5b081e10641818dd30516432a02fc0590ce6392201ace37006a349402f80591c92012470f80291e9e31cc25f8e5b00d238fc38d8e570e56393c01780671bf901a601a8d2500be016472480491c3e00a47a78c73097e48a472d40678a0204f46ae405f806a349402c8e49197a1f2c4118dfd00be09a41358e111bce374c7b48e2900d2394c03a8067001e00148be90e922160d72034ccbd08a235f471b82d7027201b47b3826080bf37f43e58779006a34940248e1f00b23924310805f1c7e0d6c38d8e291cae384472d80e1081e01a48838465037a070c6c98db5067a3d341c68de7069a0942034c05300a2379c7a68db480bf1de40248e1f006a34940148e5b00be06f4044805300a201546f38db50cce38a2033c0591c920af416c8ccd1bcd017e3bc80491c3e00d4692802900b23924336805f1c5238dc2f585930aaa36d40288127010d017e41180351a4a48ec29985930bd638da01acdfd1c22028401a8de700b2392470880671b2637f476d8e5300be38a432280491c3e204c40a8fb520d211446da8d7d03a61d8202fcfe1006b016472480351ba600ec70884191cae01ac71480690146077c02f406b8092387c01a8dd300b239246fe925b1c9e01ac6ae802f102a3ed401d8e1121a236d43239069014302a471f406b806a374c02c8e491c22106472b8dfd0db6017a01ac0591c9200d4714806b1c9e1b14245406b80b2392413380351c5201a475480491c3e0164724871b18fe38fc0ed8d92806b37f40248e1f006a016472482671c6e04fc03587cb223e0af417e8213190901ae7a78cc880b301641208d2480b3012470f805908e60dfa02cc0a11bce012470f837f00b201ac6c980e52222374a072c0530c5a0994232406b80b20dfc70880a11bce43f46e9905500d6429c727406b84ca012470f862d00a600a472b90251a86432c40f81bd03860a3c16a8db51aba08bc0a7803f063605d202ccdfd1ca6016472786810092387c31280a11bce19341bf8e1100a600a410a841d197e01ac87e8dd304ca039472b90251a86432c40a881f03861f243ae82d5049e094436b822f058604ce78d87f91df503960508de71c2201ac87e8dd304ca016472780491c3e1894029833d19b606f41c9840f238d01ae7088e5300b2393c34080491c3e18940508de706fe014c6c98465222e099440c8dd310ee433c6ae84c300d6395c917828b0d3d01ae1bf80490ad6) (q (ReplayFast.packedGroup 6 0xf7c7ce820124fe261407688d5001625ac1ef83c508b6489495c880d101627a4417876d0cce1c944ef866b10fb163c04d843909f212ba434c45b112a21f4392483d88b601ac4ff86190aee24cc9a688178b8a108c20f84211ea6210c2a181771e2e150407686fb0e1749d427a42af878a0aba265c5c7203902861f9870b0ea101ae22d85d110d2228c3aa89d3078a01ac9398d69126626147dc88071dca20f2035c06b0de601ac37688a908b6228c3aa89d3078a21a42e8824100ba261432f8fb9101a20bc286855f0ad6205a035c6b108b6228c3aa89d3078a21a403580a11162144c3718317136622b49bf40a180d61ac439d845b083a108434986a90d4e25ac4f485bb019e028426548b188b601ac45186b10eaa274c1e28241130a22b47dc48af8a264b3a456c80d11064d9439d406b8d62116c451875513a6107c21083d712d601ac49989d7100e3d4c4fb85c909d501ae22d83d5133a228c3aa89d310d214343e78177035a06744d989051de60f6ca28816100d522a622d88a30eaa274c4fb86bf130a0f147dc88071dca3e7449981eb0ba2143490a48a388b621a42e8874d07da274c80d893307ee26144fb88778b920414471421b8e9e49241d4821b0b6a1a1c39c486988b61c444d986fb10ee05dc434899d0ba2114446689d290d321dc2ab855b0ba2116c1ea932b104e4874434835b12661a1c0f585b49123202c3b6871f10fb19cc4a9487788b61c444d985d108a2274c1ed850d0e1a40544998869104e1cf41d783d7242a25ac084835b25721ccc35389e890d3116c2e886fb0e2226cc22889d310d223541e29225100e3b941ed89f70b923e747cf8201130a241407683f7124646444ce896b19824ae412289e905de106c1d6945290d30f1491288071dca116c81589f690cb04249d147cfa4e614342ea8f170f9e158a431c3dd25d521660b08f0e909f13e49ca48478ba60864108483d9f3a27da416c50d08724ebc253816f02d2115c01080db09763e8a415c3c126fd20a61ad84331d9e0fdc63348278e7a0d3a412c43909f2519427048239e2e153c03780b7043e047220cc3f9083120662e089268f8b16fc3e248178b06199c4ef48138ba214341fc821924e60844a0c87cf8ad2160c83347cd8b82271a3e4c4230842170c85947c58b8227ba3dfc5e1105a217a3d7c5c109d91e464198fba8efb42643b9c10f021600823b0c0ed09d91b5e211841f0dad1d762e289f68cdb0e1c8d94653821e47ca2f6c42308423e941d090b28b9717542284587807223522bac1772029116e22d80e1138e116c0708587139a18844dc8423083e10842e28e5f11da15d42e58919202a42640bb80ed19ad172e2c3845b01c227342e38621137215d42f68847105e199a2c3c0e108b6271c22d85871232461431089b907f21c6c80a8557203619c4336458788b646142b5858711da18844dc85cb0b92107c210866710563b947a98f9f09d626943588da88c470f9432946038846107c210862301ea17241d086028eaf20e43d791bc8e9312e402e47318eb217c2321c41d083e190a22dc40508b619c420e841f101a20bc39884788e8b3b4447447318ad64612336c5cd083a107c2f58ebb0cda3b0238dd09920ce228a336c7c11f85116e310866d123a173c8c1841f202a47343a9845b1c5519b631091850cda16344784667883a107c33340698b9601a236ec2130042110429546dba29a1cca36bc18f24a235cc2a1434b8ac2198c1a5462381ea188a336c56b0c4219b42c089da8cdb171c2f68d73288d199e33884788a331d4c8e680eb2036197428094670d0a03ac2e781eb230a485428c87328cb74acc8de4653820a188a321cca3194e3ffc659464187ae18b61fb833c8c4f06b438894188c4b0c3c1c291c08c47107c21085c91ede0802005c2f3001518862c591848c33171ca2385770f6a21142f646158136078a308c7110ac9182e04d81e48c0744c440145ed8846107c0c085428a9f174c8b64535879a3f3a26ec663102d136e1fb83ab075a0e0439e82ee873303dc1ee85c10fd23e6476b83992342216a26cc24105f1134610f8210894315ec574449b861e3a9a24ac0f503fa124e3d89158891720f46b54489a2aa4dac77d4465878205849a4407d91061f4c3c4867300fa48148ba828f04e1117e93983f3274e027a22ed07b182911661d88f30814f0fdc1798f408017002c0534451801622b221ac00b116510ce00588b68837002c45c4419801622a21e7c00b1ced0ed6005908e86ff002c7c740938016024a1b8c00b1a710dae0058e0c86b7002c788434f8016106a19ec00b0ee50cee005908c81b7002c06d400d8016003217cc00b192d0b6e0058c7885af002c4ec42d580161b72161c00b13810aee00589ba84c3002c4ad425d80162642127c00b131d09060058986843f002c4be421d8016251210dc00b23c10866005891a8427002c48941fb801623ea0a7c00b11e904d600588f28233002c15d41098016237a070c00b10b1017600586188043002c0104019a0761cda005c019001637e200ec6d510e5006600c805d116100661e789410032002c736893907ba0f1422e893704ea473c6ff8c9b100e20243ff87a7003a16e43a98950803b0864005845d1b8a37fc49b821f03ee07d443e8159063a1cbc39583491279006600580191bc6250200cc909078a) (ReplayFast.packedGroup 6 0x1cca20ac5cf07d60f443ac8415121a1cc236bc6a9048118660a986188ceb0e4c1be45878b72161c3aa8a6f14fe190ea1d8ed68c470f747cc461980e206da2c3c41d144e22f42c345ed8cba427496f830f0c19161e20e8a27203603ac2308a6f0b0e0f741ed8a4d14ca1afc10e8e55145e0c0c8df458788c229bc51f83cb217d118620e85cb144d107620e85ed14de11843a98a830b721862230c5ed14de0f141ef846107ae188c3168a4d0806161c403462388c21dc494945ed88c21d542f6846101c22a0c7638a7b2172161c42d45eda2de29322c3cee51f3a29fa240d26500e911862308a6f07be28fc8e7880d1106120452689f915061d4c03a86b10d7e1b04246d3650a91120651f92c914fd11863aa8d2d08c111fe08f8d7e88c328fc1e88a5b0e7246bca0b8a2e88470d2411093ca8843267c85c441d8b9229fa1d9c6710bc508160708a6f0766175477c8a652132081480a43b38b72397c5414205840e08141d98a7f1da2203c41f8ed7083a2a0a10dc7f71dea0f6c10d43b381da044c1d98bfb1da2201c77a84210df649cc35882cb048e2e2a210ccb51715107e32e905a8767081c10283b3083b46143a993251c250ece089943b1dae3b444038ef501da2ffc35d82cb048e2e3a10dc24726a1076e21e920080d7036c2208f508063108420f806b03b615bc10d89ef006203b441d4031a13200c210dc1db0ad600c4313806b0af60fe410d85b9083e10841d985c11076177c07688671f4e20443a288ec876701ac0ed857b00620fe48fa88f886d7198c230434f86b6204a0edc06b03b60f141a785c106d6161c22d89aa869f0ecc0edc21b00d61f3403585b908461084859834f00d616e421184212166177442d88430436076c4dc841d083e11fc67b8ce3092233d223fc21b03b626e420e848119d211fc67e4481843601ac20e8423083e12042468ced0e2a4b6c678855313990d3e1a7821b083a107c6818cfb19de12040ed89b8869f00c41fc821b00d616e41a785dd10b617b44e388170dee27344c6904523ea23b22f6c3b3069f086c03585c1138e01ac2e085bf00620fe41a7806b0b82188c2f6836a8c4701ac2dc83db11f21bdc4ab89968bdb26ac2c3d2030061116e2f08f9526fd0ece1e2806b0b7217b21b5c7c500d50d3e8fa89ee806300c4035834f06d615bc495436b869e00c410d891900d60dac2bd8ed111ba3204488436b806201ac2dc880f107e3b5c493434f806201ac2dc834f103217721a7c031043650ec48c421b886a086c01885cb00d616e42118421125616fc2c390b2843700c42e5806b0ade10d449541db80d6107420f86710f7e11e2018c06b0b72076c3e48caf08b6076c03585b90f920e6c2e185dd10ba1e9c0fa8159083a107c3218ca3194e148c2a98cbb0e2a00c20edc45b0a1a15ac0ed85d10b4e48741d987370dda0d3c767909104350d3e1a7836b0abd0ece2e883b28b4f174428687330e721bcc1d9c3a9075e10cc90a874e83b70ecc22d85a703b601aa241c38b03c90ece22d85a70ad601ac2bd843511da120c64089a5060e116c21a8c81134a0f8c2e8850d00d6170c2dc85df1d2e216c42e81771dca1fdc3d3900d040207d437d87410e7a1c2438680ed02b20d544e3852d048a188c379897707660bba2d3c06b078a0f242bd8755090723b4491898c88b701ac2dc84830b4e1f2422d841d083e32bc6518ee9194d169e035857b0ade23f2241c06b0b8616e42d38483139a18661e2860b87be3e62241c5a700d6170c2dc856f0dae4ea43e4886707420e6c408848308022692241c5a700d615bc2dc87c907420e6c9d488671022477c430882f0802120c46180f5138d120e4a5841d083e250c3058483137219d423c4483883a107c2c7809b19aa33dc6748c7504ca09a424190c71995182e20f860b0b1e41d467b460b883e221465346038b1e182a2d3c06b0b72169c2b785870f91169e03585c30b72108c210875513de180c4678cc322b6169c4bf87bb1f39180e03585b90c05161e20e87550cce33cc2918d048aeb0f44161454982121cca230cf6108c2132e0378f1680d715d422d86e50cce274c26589330a9226cc2ea83f908b601ac4ff8423083e40547788ef902ee24142bb858710961d742a14587878a116c40887a3080207241ee8161130a267408985868a93116c2ba86e50cce274c2a489f68997116c2ba86e50cce274c03589ff07be132c15789b28997116c03589ff0aea1b9433389d30c322414265894b1339132e22d84cb13ed224626d94528997116c2ba86e50cce274c1e484cb02ee0fcc1ef806b13fe171c20088071012203477287a70fa63e7493f8201130a2354076800b12d646f44f4883d1122136c39d94530d420874453831787020c5c120489188b609144a988698ce6088c136483d8e6e1ccc1d586a70d4208741bf8fdf0481132e22d806b13fe0f7c265466787a246e22bac45b00d627fc211841f13ee17142ba89d307a211443aa85d51f5224cc4ce8667136644ac48281810aee05842a1928d0391199e211841f0e0a063c7a590408aeb116c4fb8667136615261ed845b00d627fc38282af12663b44403845b00d627fc2e28423083e210c2ba85488ccf116c1e2806b13fe27dc2e2883d120a199c97a893307be407491285391121199e22d89f7107a241403589ff0b8a21a477288171266)))) (q (q (ReplayFast.packedGroup 6 0x1fe107807d040a17343a9877117760314625807f16924ce42e480f51bee0f6443787850e9e16644b6407f8ea601fc82e8aea80ff1d4c3ea83d5181e0fe43b88bbb079603142e6816103e21eac3d487890f3a04a403f80ed1882084427b817727aa3faa107c331040a01f41078c5d078a0efc57b85191e0a2d5228cc75322ce164428c43bf80fa1d4c102840510161e747d48c1902c24d5c3108c52841f01f43a985cd066208141df862d23a20f5c358932d19221eac0768883041e23e447a473181ea238a325cd3f15710efe1df833111664bac10243bf917a0bfc476433180fa081462383310c962d2462580f50b9a1d4c31691d1077e1ac4456464b86620814623864b00f9186630c82e48c9716ec06387530c5a22f41df8bbb18964c1466f433197da0cc4623881716910cc65f68c4700fa1d4c45e8d3f1775064e063864a81df039c46d8d5e80fb064c102807d06622f340628c4f007230841e089fb080a39bc4038809101a166c3d387d70f1207c414a816302ba318c6fb812916ba03b407880ef1e2e1d9c0bb819b18760f6c18388cd0ffe1c0c37f827910a513263eb83c107ba09d49f18f1a8663313c1eb8405100e20244058ee50f4e1db49968c611e52514c37286ed06622ffc1208b8f0ce61c7c37d92730e610cc601c8c21080a20243d3932d18c23ca437281bd18c60f74202880d11061e2440487ef100e3bd41e080f70d76178c28386cd02560b34339867119ca469a14ac69b04560a520c9c20503260cc42dc943b1dae39bc5e443998de60be2198c193073201f42dc89f90662190c5ac433184fe0f5c10283f703d60ef426486ad1e524acc2dc827f28663b5405d815905720cc486391db263a163c9d744c98b7250ec76b8c5d25d632441ed80ed23fa30da0c9c205032623ec5dd44538d3a13220c9c39900fa0f5c2dc89cb040a06f46258ed710b621744308ee50f4e1fbc419878908a6311c3568f290f7e2d2407a927f205637dc9be942d072a02f4061812103ea052c0c947bf84fe0fdc0f583bd0f7e02ec06b80df0252093c97f47bf860a1b9413f82b904420cc460783c90649114e0638d6b24123bdc607439988a608141cc87c50b723b74470439988a6081403e839912261f243df43998b721ab41cc864317f50e662dc83c507ba0e6475c840302b2202440787a7107e50cc2f080bb0ad615e462b8439263a4eba3e4d2eb19224c3c3e44913916627e49758b54904319cc8ba8eff0e3d114e2dc8bed040a01f40de8c4b0b8203dc35d8ed710b6218477a8f530f12220c16584f3025204ac9ff86cf04d2014c237845310420002488c3c31e0d1e5e41985208327064c0a9c797000501f6102815300fa2bfc627803918422f341e38fb28e632d741ef873080fb01f4488807d040a054c84c80ed0bee241c55c47cd878616dc064869d122642e42ce84c9107220443ee87cc92270f0c42e88670fae20443e6c297073e473a03ec153040a2eec575946110c201f45be429781921a7414b47418d763fc20a9c20502a61f346278b5d11320f7c3a047cd82a61f34488c5f713f22a5a3e6c1531692170c2dc820515d61f342ef885b10ba3b943d38f9f242630a46078f090af632a46568593093e4dd45be445f9bae3ca20a9c7cd03d609fc1fa929f07ae175484c901510ae054c3dd821f036e39a422f8f870d821afc12081090d521cea3e6c7cd040a2bfc6278bff007230841ee83c128a2058471092eb101202ec63087ef0d5a3ca43728301271e0ca23e6c9110f9a0812488caeb060237c428186ad074e4cac607490f8d521a8c02e490d9fca36b23e6c5f70f9a2b22484c66f0d321b42482c5c101ee240e35d91689157219c1e088aa91fb0dcc36f93aa91f747b462548f98d3a1b3247bc3c903ed038e0718fdc91eb2c5c07a8bc891e71b3c994871e91e320447dc443b8876139a3e4c3dd0f91230e461835491db081407388db1ac512062e1848091d31d9c42948e79dae1ec481548e1a3da2fea46fcdd9227e3822425c84b164a03dc5ac48dda616409c8ff4635a8d218d468548db818e03145e246358c6a31a2428c85510a123562e49298807f1d6c3de4031806200fa01ac0310069233e018929a919700c49e948c38062269a45cc03119b11d8e0188762800700c4001476980621da23adc0310eb5214e018885290d700c443545f9806217e2428c03110a11d9e01887668ebf00c43af48b7887a14c2459c3df07ba2c92458c6710e4522b62e48fda9153172407a8fda912b22545f648a3969222567ce8c4a80ff01fc0964885838636da425c0f301ea2fea40cc5eb1c31205e20a8c4a8f9b0e6457d47c987b62f8a3e2cb9b07322f223dfcbf718ba0e6635d83988f774c2478481b68f470c1c8b5475d8b822bea3acc4390b2651023a2d2a719fd1d064038ee50e6349fc63144818b822d62230c4171ce110761fc81eb07a223943aa91272212412480d44158b921aec0828f9d1eda45a2102c41d144e10542ca846114de0fe42408205142a0cf41ea940d14b5161e2cf87ff255a0c92290c5950b3a1bdc99585310d2644da211c3d50d261cac2114481882a2a0c2e08a7e882b107451381eb0b0e2a0c2e7841514de0fe41028753067a28543a6874f117a0f5432e8a5b02c2101440688830a421afc24086930a91148632e82ff213a40b46ce92150a42) (ReplayFast.packedGroup 6 0x16d421e84bd241a5194347872d1a2515762fb8af48ab310944d244558ba611542ac855d0b6a49cc34586c2934b175c28182ff1be1267e9db867892e325c4a49499d8b06402a4cdc6b10d8d265e702840f1be126560b08a4285673dec81882b281670ac405985b4932310fc2954425884a1dc44c8420f841e36fa4c8c42510e50bb684e82ec931f174439e85688c231a8c89c41a3834618424c6c50d0a55261e2e88da8884b1d542124985887e476a293c89b0a4e1cea133ce611cf2099c7504983802e00249fe884692ff372c69e82651cf906e60dc8d1692fb16ac272497b8b6225c23b5c1ed0ed525de07980f7152925d615b863b056125c69fa83bc92df31146b58c0c8f5b1eb476b496b823e25346ba402980523e4a4a6c96b129a2d1a4b5c0f501ee2c724a9c3d31e1925062e886a30d5225841ad8d68922f175c9f448c9a8761772371c3db07ba29122afc50d0dee4cac2e886a30d5214a4296835b226a157c45786e290e7175c949460b8df21f222a9c50d0abe01cc8054425884a4d04286842506360a2c2eb86f726561a8c35485d106b600bc2818ca91c6a16d436a89bf1be2355c1538dcb005a21ca241c81108060f6c1ee8be088af086480a442787ea09fc0f583d32132022c9848117022a087c02c80df1191109621384250b72115c5298a6d079214342c18ed710b621747728f530f4e20cc74981f702b202ec9d88a6b09660f5c296920d085a10f426286930906287c48c827f21b60ae2241c3d70aa5115e212860b0782120c22b885d10ce1e9c40892131056245c9128c811405115e2dc8ed708ad189e2e084b309d9182e22b84250b720f142418a1b136a3b5a241c50d03d6174c2da84b107ae115c2138583213225040769423088e20ea22bc4250b7229641e084571236182c5124457884a109c2c184570a1a29648228a13200a09848948a7888af10942dc850d084e160c52c81eb0ba616d41eb83c12132189c4a080b714c6508c80283db1da20c1c33184570e12512440388090426243c05d87ef12a614b2212c427084a120c4b5896f0b723b5c42d885d1dca1e9c6b58e93242605649d88b4515ce40ac6408c2492df2d1c2e185b923d235ac7498c4512db05649d8496b884e1434241842503d6174c4b585b91dae21743d38d6b1d26484c0ac93b115ce508c22385b509624c5441d496b884a120c1d394af15d1120e2128427181a17042dc85df10b63b947a9858307ae25ac59580f5205607f46008177090525ae2868c0d03d6174c2da84b10aa7160c2869099128203b42a947af8eda3edc5b745538f5e111ca1144838ba2154a212c427090616e44fc896b084a3b5c42e88670f4e20449968ed5242620ac0ac93b11526320459d442593f20e9c54a8c81167a0f6c76892eb101210945a9496b8b7227e43218b3092bf1bb44adc241083515962dc86428aa71c446d485530ac9120e2e981eb084e42641eb850d0b06189c2da8941016e0674a1184570426120c90649538dca161a212c7a7084a4ec24a0d0990ba614340f585b5016e189c1fc9015252e069c7799113011524f61ed89568aa71ac422384f2884f175c49e85b9084e294c53685c10bbe21743d39213141a16144a08944884f24f42dc85530b860f7c2ef8867102251442dc85c307be29542bc84268aa724f42dc83c512a6154c48d8a210bbe0e9c2bc88671f4a280c40883db1902245a4a9c93d14aa286c2bc85e110ce2044768920314a124f62eb855312a6257c2e185b90bbe216c42e8ee50f4e24f48aa896b0af2256c07a942d02ee14342e88505195235d471685b50b0a3dd447d806f0e22483a4adc95b15d125ae61f8ae520563204611493d92be170c2eb89530b72177c42e87a710b63b9449e8c0d227a03d48158395285a300466f81f702ee17443888c0b0176402c3568f2912d3148c8ed495f92a6175c2a98b4716564ed42e09045151e256e2c2894492a727e42a9943d0b72190c4a8c579169d25360798bea8343158c2af81a1210525261a59098928f110406f84e6928b1414716434b833a174c1a590048aa7175c28294af128912162a98484928b480c47d406784fe019a4a1c3931c2525062bc8a68927b15e46044939871a384a49bce231c5e119c2378e17007a3472499c43d095524ae49589319262119ca4849319c4e11d468d492b9c2a386c2378d18924f431c91049258b7224761e286229237170c2e08a249233291c7ce8a6c811709fc045491794be294450e891387be5142488c5c122d124162e193e4890b49cc8338f168907121424148fb871a381247cc079039923d64b0892c91db1a2c05b84bc91c3170c5a948df911e22ca46dc3b7244522ce1878380915b1e342f0484b9d7a4de44f38eba902f0e441a344d187ea13423e4c43f0a511b8e22a805c8a27144c37147c5802e145489c47bf90ce2044a28462187823e6230bc315253d16464828b4684230efc03e916f0b22175c1df87710a0608422c8c3bf11791466123867311bd13de30b9173068d0efe3aa807c84230814425811f1b0d083e0df8da080ff133c281407d842201fc107807d0b9a1d4c3b883bf23a21b04358848d8d7e10142a4937b10190efe102811f10963602198c5c91221084603e807f041e1d4c3ea83d5203603ac32e86b1117a1014108880d0d7e220c246421180fa417417f83931d1d)) (q (ReplayFast.packedGroup 6 0x18e434386ae8f9b217446d464f87b615622aec55d0c9e244454788ab084a280c3e68a86915715743278911151e16dc20b88ab150e0f0c34e89bb0bbe3e6443083db11062a3436686b1130d22ae54788f5147e2a545458a8d0b8222ac85c49118c9e15744888425146a280a488c64f0aba244454389dd1529193e2ae8a5b084a170c2db85df0c9e279c52dc55d086a170c2db85df10c2219c441881114b61014558869d22ea2a7a52dc435082e0fdc2e885d704fe214447a83d7147e25ec47d84ff148a1afc360873d0b0704242c18ef3201529162e88d692322029c38692b49223105c3aa8850806b058c0ae80348c9f21743d391bd13f22ac22aec64f0aba244452d842514c6032434e87cd28c221744198a4494c717dc5874a5b9222193c2128a3492231574327842528c221743d3942e8abb193c21285b70b8615742ef885b1dca3d4c7cf8a5b122216dc2e185df10ce2044430888310ba20cc06489d70d3a482436686b1130e309a488c9110bee2ea2488c9870d6224442fb8bb894b7193c212855d146b1d540738f44922303d4488455d8b8616dc2ef885b1dca3e7c433881110c2220c32784250bae28d42ae8fa10e22261c01786b10a06296c34e86c71c621c543958e3494b7101451b455d8b86297c1ef855c946b170c2db85df10b63b947cf8421084a513c51a4a5587de3f3a2aeca350aba297a522d209168d27fe0868111004124f68ba8b7290a30fdc2e891d10e9a1c24360827f05e60f5c47a890f27e1193e4ff893d0c9e21442e189f70b86216c42e88671dca1e9c4088f9f1132512a327c93d13fe193c428d46110ba219c3d38811080a49da327c417069a24f44ff85330b861c444c3802f0d621afc36089f7128207ec457805d0c36170c4fb8867102221743d391bd113227dc42f876d10c2220c42d8f5312ba2ee45b1857b096619cc27586c70e4a193c34a88509283219c408885d0f4e16dc44c855a927b27fc2db8417148a250447a8a55217217044cd8b31127a2cf252ac85d10ce1e9c40889b5078a45549bf8b2894a30e9c58049418b6e170c47a8a51123d23d61fb82f3261232641fb82f304fe250486b8edf01b208d447a4a518b86216c7728f9f10ce204444c83a71801293613f838d26ee32644a04a45882e28fe1f782f304fe261c36083d70016044464c808b1f0e0c5415a4a2f8dca3eda513c69d241128864419174942b1a748ba49ffa33a105a4fec6b1122127de2db891e93eb0e0c4e34805907e1f9a17ec2fd23910e3e1f685d107a21d548d98c6d1e8e1d348379109071e3eb4a3147db8796033c34e88050fb646624f7c3e1238520162db883f100a46aa4f5c5790bb127a61c791b293cf175c494c5031251207640e885293bf45545e944538b3a114a4ecc85b0d6227624edc5c121721aec42d89d99ea624424e9c5790af62a424e8c4ff1c7127362bd8579158523be0738d56856b053c48782b7056a0a0c477823700b9214636a885091b7170485c45558eaa3d1a20bc435082d149e0238526855f0f8c15744858aaa121242cc3c910b114d61e988da87cf0f9c29a4211884a08424e3c2f11fb126e61ef901c8abb0f0c2bd8fa488af46f45dc441793721574562841708ae27161ef83c50ab1157620b84571372074c2ae49b9882e115c2db89ea88af105c22b89b90bee2a4a4e0c5f7151126ee2e08a949373105c22b91290b8217dc54a49ab85020a0c25e49a59da22a3248ecae71f3e309220bc457082e2fa45f58b1d0b8616dc2ef885b1ea617445608ee51f3e2f6c6d486b1096613ac2bd871110be1db443088830a661ac44b9802f0c9e2da433987250d8e1b5434c869510a32144383441788ae24744d28c45168a105c7ce49a58ba2115c4d28da90b6e266c4d585de936b455459549ab90c2220c42d8ee50d6226a47ce89ab0d9d269622b899b123a26946228b45184a05fc7ce81050d763a5c3db85992319269622b899b0b6e177c42d8ee5123a26944cd85b70bbe216c7728f9f168e26ce35d89b190c2220c4d4c6cf0ce62c0a4d2cb371f3a309a4cdc5c10b862d1a48ecae715d22a3c2afc5b70f59156e8de9155173d15662bd9458890746f4555445788ae156c2ac855d08ae156c241855f0bee2b1a2afc5f70a433f8c55b448388ae156c06988bd0a422b1c1e283a728c22f54433899b090514862fb83dd07ae16dc1e2862308063ae44038809101e05643f78833107e17842b585210a1a480c569852d15be0c1c372872b0b0d115e22b85c10ab624942fb8ac488af156c2e085b70bbe219c408885b1ea6157c2fb891d1da22afa069c0d901a6115a2afc5d31b5239ec35889a48ab7157c6228be90ab61aec2bd83a718163bdc637499b87f2174c0f581ad1b521c4418792df0cc222ca2afc9a917d617042db855b0af6176c42e87a7237a2e5446b8bd110c2220c995855f0d261a8c354858306b62f9c939867113351cd61ea86f50e6926a62ad89a909425184430885f11061db44d586cf0d62469493949ab8ce62dea4d4c5b70b82177c35d885b0d1f3d4c98a91688ab72b04574855b084a28346e18ab08ab72b049018ae90ab61aec34749a787863ee24d2c0ed1221156e2e881eb01d6406c84c901511da156c2da468f8ba22ba42e08ae7096616dc0f583f921324054076810b09e208643b788610bb215ac2bc850d15ca) (q (ReplayFast.packedGroup 6 0x24a202dc05b041a156c07482530b6e16fc2b885dd10ba1e9c8de85b70b7e15c41ec85dc8f9b10b429743d98baa0fe451e8b6284a72eec3e691bc81d3156c129805b0b6e083445d85bf0ae2177442d885d1dca1e9c93b89bb1f360ed48fc925107b20e54076944b237a0c3c1ea8b9503ea07dc0ac80bb0dee4cac1a49115224218ec5b1853102821abc0748fc891772d245dd85c31441156e696825380b616dc106825310aa156c5264855841a17b62ea83f926e6405484c81eb07a223948d991091325094e02d85b7041a094c2f6855b8b7e15c42ee885d0f4e156a2f6cb490b86250485c425380b6083412985b70ae216fc2ee885f0eda21743d391bd22aa199c5178b5e84a7120412989dd208a2e92129c4211791016e02d82530bda16dc106885500fa297c2b8945f143e07ac1fc85d5202a4dcc436d2950f764a5a42ac8bb0baa0fe41e985b7041a15ec42a82f304c60e4443685bf0bba216c42f8a650fee1e743b6818514a22da41f090c314f20722528c1cb00f218d242ac8bb07f207ac1068a5104fe044c42a8f1694a308342bd88bb0baa0fe41e9826314a216dc2df85dd10be1db43ce885b0fee0e44532818514de2da41f092e1218629e68a481590dca479a537c1cb039201e40ac899e94cb28f45b94a518baa0fe4436c86d28c128767bb9272917708340da88bb0722287459b81811b5928760c28995872236b22f6c3ed07a608342aa899503d617b413f82f1138e4cf493c92a7121d17b61068555132a07ac1f6875511ca17b480d499f9a661f044cf4995840a06d450e81811329287650e8185132b1d546db4417893a13fa129c05b041a105c12948bb8b6e22ea129c5b704a6293452885bf0ae209fc1fb82f30bba21743d3899528be26d40f581131e2e01c6172807120fe4a7a129c07d04a6294a528ca4d0b6e16fc2b885dd10ba1e9c52885d507f2484c4faca3d16dd26569098c00882f4e1410684170b6e15542e58994882f1554102405b841a016c20b89f51e12247c03e8c990ae232b451580e92655247e784853b85e6326220bc41700b60c3c1e985b7041a14ec48f8a47076a287c92e88a3202a0a0412e81732685247e1e9891f14c7497452dc8a3050222e618786f711720d2248fc5b70ae216fc2ee885f0f3a218444183f326561a4c37b830f07a6237c1a48159123e45d458148dfa6560a9c99588d79932026245cc17302d609743b98f1691470f4c92e828107e60c3c0f59319046a08cc10e825d24e6237c78b453b87e62fb42bd85e10a761754436ca3d16f914ee2bd85e110b63b944514417916a016e02d85b7041a105c52685bf0ae2177442e87a70a7616dc2b885bf0bba21743d3885b1dca002c076811323f226d23e6c7a70f9a312a20bd38500b716dc106841714b616fc2b885dd10ba1e9c02d85cb0a774554529405b882e15c42db85bf0bba216c7a9885f0f3a286c3b685d507e60d3446b8989147a298c37287210e4a1bec37e87010ce219bc93986b1181a12cc8b484eb00b614ec43690b30396072445c80252461298e1eb873b0d260aec839927291af16dc2df857111ad296e1028a1b149b0e9c6074a1b8eaa487a20bc5b7082e294452689958b7e15c42ee885f0f3a21743d3899522aa286a4cac3b5132a247a528c5bf0ae2177442f879d10ba1e9c4da83b5123e05845e84a4d949a15c417b875514a219cc7518e9f21de3a92526c5710b6e0ed42df85dd10be1db442e87a722aa2d9c51fc67313ef1c943728666882f105c24089f6882f216c42e8ee50f4e105c9098b32882f170c2db857b082e3e748aa8c1c947b217c3b68861110619cc7938f1926d128d61428a54944346f43d3885d13ed284e1db83ad0689284613a842293fb0f0411193cb07460c8a4ddd1bd146d26b67848b3681df08141df821101dd247e2b89344923b288443048bb969222ec6144855a16a1eea20bc9ad17ad082608993990411000e42a8002876b0f947cd420d841a0ed420b8425156a28448f68af4882f16e41da820d086a2b9c20b83c528de2a4c0898e7b15ba0f6c4dd8f9891c3170447049118a1a524a455c3db07be2cea327c6711d5d0ed62fb8435076a10941068a6b176e47b462245a7a2aa302a1dac20d086a0ed42d385f70ba607ac2bd85b90a1a16d4a4d8bb7079645540fa8c0b02b21bdc99588ab0a5d169e20b83b507ea044c91f81ab1cf609fc1798d34876b105c1068435076a169c4888b4516760f143274911886a08342e189110b72247a488c85b10ce3b94408891d13ae24422d3c417041a10d41fb83b504fe0bcc1eb88f5149a32741de83050b4e16e448f885b10ba4f7c3d3915518090ed651f83b50bee2d121dac5b9123e217443387a7102222645db83cb22aa07d460581590dee4cac18783d506920ed411c91b493cf16e4a2f491f8b86247a4ddc5c115e924465898f9f175923be8aa8b2e8b4f0e9c597455da08a2cba152d21d0b4d08362ae89dd0aba0a942eb8503084a083450980c911dd157615285d70a0610941068a0701ce33aa106c5d7082e157415284251376140c2e983f501ce42646ab820d240603b4067857b0bc238b442d88670aae3d4c4088d6913fa24424ddc5d70aba0a94281842501ce26ec0768d57019e2766063857b147a28dc2f089d911c926ee84c855c92233b445d742a58aba174c15284169157) (ReplayFast.packedGroup 6 0x23a45ff49df98c60abc61c462b882a26042e483df078a102444c89b9019a0304404880d101606340c4875b0ed21e9c441876d0f1e457c0b2898114f22db2162c3df078a2ff44f98c630b8e100c4038809101a202c77287a70fa6220c3b6820103fe277c8af80f9019a00c43de828b171a19cc7938a3d058a18ac1364aa18b0a0a9628682a495232c645038b5a94cb2f2c6318a6518712a0e53f8d3f140e2ff253fcbcb082a2e722bfc5330b0a1434806852d0df61b94390871f0ce215fa53dc65b179a2f2c1ef89671eca0f14204889913720334060880d101606340c488830eda1da45b28a798ce628f4537c6cf0d671adc35988ce84630d6c4574229905620343e98673048e08a41364027804e08c2474cbe5055e2c9a34ccb19055e2eca118c18703161d7c3ad87790f7a0214118869926411bfe1a3872b245508a60ae88c1198208a40c586838dfe1c0c47444b58ed2233a13ec4b50d6a1a5413e868294cb4b448de4a57819e2ef2528d22508020f745934a4d8f8226d433c4a3d8e4a14e438f497792ee2b1c07a8a88945f033c55b4a218466008233bd09901da3fc219ec3d5067913161ee83070cee269a254c4c509522884a568a16944313142548af915fa281c2aa8aba940f16ec34e80cf25de46f24ecc705119924061798f2c898b12a457c84c5142e00e456b8aed080a20243d38d6a8bb7049c56b44c589522bb42628ccf15962bf41ee86bb078a100c40688831e4e2aa2262c4a915322be426285da90c708743a844c589522be457683df25722aec1eb890104fe0fdc1798afd10c6118c4ec8ad7081202ec79682b119321a4c04c83050989276657688f5123e2bfc1578ae2898b172425983c50b760f7c204889901760304403880905623b943d387ef10660884100915f098a0c9408088cb103e403a431c4a905e613fc6f8477ba2ea2aa2254c0e10ef62764254852195ce2b0469f8ab0895327642548ac5156a0f744d388071dea2bd496486bb15263fc41fc80ed112512a64ec865b15560f741e288630806281c40688830a42178c33884a91565279e0bb880d1e3e3c5a4efc5bb286527663a9862d07aa250a38cc02f1e4a38f438c8e46936b0f5c35486310e7524e61c98a550721185e13f83ef0c2d24a62578659094d1dee3a9813512721d4c7d447758ea637fa30fc5c51205176e565841515f9169e6678a9888530604043c92922a9007e4da855d0bb6083400f88df00b6021c80a85d507f24dcc0db909900fa15c42df81eb0852219c4088ed114d647c45db87bb27f9021e4da85a7024a157418d808686b3165c3ba4087830a15c42df842910b6217c3fb88430f3a1db438290c325c2151c9b4854506b2072c0af805504d2187c237850b010e1bac444877a936b169c46f85db00b63094a1d84288b4f237c2ed805b041a169a40bc2a7102d007e46f85db00b608344ec89b50ae216e4214945f10ce007c5a249b5984a271459d48df9a5a15722d3cc33188e15ec1ed88df0c1115762d3855c93270f6c30448ef8656165ca2f455d8bb6083402d89b50b7e15c42ae904513ce3012472c6e50de61bb445ac72104824c9a39ad4471d7e3d7a2edc05b041a22d42ed85b90e6a16fc214855b0d1a17541f98a3d16f11cd634683d524ba09cc1878c47080a20243d387d726561bdc7d48ed502b2108c1a488a317891a361ea925d0eaa23941c1901b0d1a1c3c10e81fb0e6a18ec96c45db916a169e2ea805b041a11442dc88ef0bb6217443387a7102210142d348ef9832411446fc5c118b922d647788b507e6016c10689d90852219c4088405085221743eb87a70b720c3c1ea8b451f360e7c1ca81f502b24cac37b86930692088446f8293176d23be02d820d0b7223bc4ec85db10b6217477287a722aa264a4eccc47138a2d52477c5b907e6016c106875507a226d42ed885b10ba3b943d388ef22aa0ed48fc89df01da305c228911d0b5a199c8e38a570dda1bcc00582f51a02418c4ac49b596aa170c8228c18935b113422788e89327302ca2388ee92df4cac37b8689068602647b5432b87c61c141954941a43e17b2494c16127b923268de8bb487b30ef4144928107b122ee1c68dac90db06140c08b368f9b097426845db8b7e3e0a2c8c3c328dd156e2bd88c888a7114c21042b787f2186478b42538a1216d44d582b701d31a4c39587cd2311016e2fb805a8193140c654405b80b6049412980e90bae039c84c80ed0a06355c06489d887b34a5478b436f8baa0fe497942538b6e016c09282110b7e15c42ed885b10ba094c2eb80e91ea61e9c28185d507f207ac092820d202a4dcc655836f10da23ea1b7c125213203b480a85d507f207ac106836f12de3c2414bc297252d0dbe09282110b7e17541fc81eb0b6e12cc8b490b30d62142493985b506de26ac94f4297850202a494a42538b9603a2077c7bb202903a602d81250b6e03bc2df85710bb621743d380e904a649dc129805b024a03a42db80ef0ae216fc2ed885d0fae216c7728f9b223a0e7c1ca82971771094e2eb805b024a03a42db80ef0ae216fc2ed885d0f4e216c3fb825307b20f5c09285031952022c18289b519be26b41ca914887b3016c07482530b6e049407785710b7e176c42d8f530b222c72129c5b700b6049407785710b7e176c42e87a71f360e5466f40ef841a03ba074c5d7024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x514231dcf5f0c5504ee32d813b163216ec1fd84bf01660f1431d8bb31da220243d381f502b20f6c4ab8ba72656418c3498fa9101a220c41985d5179603a43c386cd0a1e14345ce86b10e2635a231dc3f302760fec25f80b30cb62c640f583c50b762f2c3c38b9d022639ec78b8bcd02ee15dc0438ba707aa0c3c6a5932b1f920a14357863b11711e1e1ee86bb1f72255c4068ba7110619d69b2932a82770fec25f80b30f0e19d47b2813b176519d61ef8675239d1f1e1ef8c1f11aa301a3dec1f917ca0f0c61c478787be0fec25f80b30f0e261c35887bd16ca226433991708f7b261c358869d239e3cdc40647878f0e2f341e292ec8f0f0f7c34e91cf100e203477288831ebe45d45c746e183f22ffc1e18c628dbf209c3a64675900e3b944068883142a18fe5c692f116e918ae61d92f118c5185e1fd84bf092e02ca16cc2d90ce9125e2dd895687873e5c52842eb87620b461db831305d509264038ee527c102ce0598c49095209245ab82d1078a03345fc83dd295e426480a92f518c203b40bb8c5f186a0dde35d87de85a32f1c1e18ccf21324bd45fc80ed18be4aac13a86bb056b2314166424981663124254824906ee30d415a82af092e31844288bf8856b0ddc61a83c526fe0abc4038c610fee174416888f518be306c2e4830713720ad498842d186ee30d41e2937f100e3b941688bf886ef0f141ef818717f20ddc2014497878a3ee41bbc8071dca0b467ce8c5e849302cc2548617178e0b4461a8c4907be27948e78807101a3b94441925104923182168c3f718920b445c486731c96384c31f83851baa088c60d42d18786275c406880b0fa6220c3b68b890ce6317c2e489b911c605dc07691750d26125c60d83d5070a43641bb8deb193a0b4230bc0b317f22f1c28cd2c918bd09265c4867318be1724100810101f645d434b82491246306a124c80d0fa620243f783c304460c1c136893b0646092446588ce892f05dc111826d1902091463084db0f0e28f2192c0cb0105082646585f9119e0c2c192418b87be1314183815d11961c9c46187030bf10336179827f031502ce25480cd0412313428c8c2b07ae02cc5bf861704fe0bcc79680d90c3e125c39d461f87ae09fc79683f7261224b436086bf05ad185e5f786bb048e15fc1658ef510fe3c9a059cc4d0a3230ac34986a916fe19cc26b80b30716185c5f7827f05e60fdc98489611e16036449646178d76091c365887f1dea0b2c2bfc0ed020a42645a540b38d262dfc26b8c2b0ce61aa41eb857f04fe0bcc66783f701162d2c30b8c4f0ba223d44bd8611000e45e40594617860a0fdc179827f0e0a4604076919105d6429c36f8eb48aff2dfc3398c4d17de1aec1238e7f215614ee8108e808a334bd40c38b4b058b2fbc62686bb0b920414114d1691ea621fc7938b7e84132ef434e8a570b7631348cb8833110245d45bf418b82360fd4104416d8baa0fe43fa40cd82da03340c38ccf05e60f5c114818b16ba23d41c582c5160d062e5ad84b3078a061c5a092b707ee146459a83ff100e062c182853b1e0514665ad84b3078a061c5a083070316201c9bf422987ee061c179827f07ae0f7c11485d111ea25ec2dd944901763cb464c82b10c22001c8bc42c58ce63a249df90a714890ad637d873d276609140534229830e0bcc4ef86e10b9225d20c5cf530fee25520c3c3f705e609fc1eb800b0222326430b8f87056a095436080a6819b0f5c25483c5058a4aac066822917ca2f640c38b270baa52bc84c901507f24dcc5ff810b02ee093c0b3870504662db41ff8673100e202c3fb876d06ae1c7c18292c2830f2f640fc892314f1033695583c5051608a45f280cd164e52bc80a8bff02ee1c1490c40cd97ca26045fe92ab078a16ec0fc85c9113229e4a2489b91012174406680c102ee061c0c587a70eb63a4c3de81590f8d08a611483c51f722034441857f295e14622bfc3c51f72203444188071ea6146484c901501da05dc2bf86730436178c61c457f971a187c5c7451996b652145834229882a08a44ef42c589524bd425482c517fa2c9c3158c8117fd0b161e282c516b63ee435d880d11063c9c58342c5882a320416243a596e2301c1c5851882db12a40b683a5140e333c58c85c907be259c1e284a910062ecc34c8ed1179a20244058409137217443d3876d019a03040bb81870316457c3af8159109a15fa401cb19190229ec4a58ba68fbb45d458343a594fe52bc84c80ed02160f141d28b9d179a171448188f110810e961e285bb213203b41fc94af0baa07ac25980cf0d3a465c4188839106a3d4c3ee919926ce2ffc1d285c5100645a428486b10b6a49cc20384bc94ff281c53f8b1882db196c5e5405588f20154041c75f0105059e0b3816d00412ad60bb80ed0ac61cf48c84ab387920f5c74981f702b202ec296872b1e592556179827f07ee171438293b3048a029c4aa82e492eb09fc1fb83df07ae102444c80bb100e3cb44ba8c991dca0804076801905d51b864ef85c905e609fc1fb83df07ae16ec20488990176201c4048f2d193225d477287a71066022c100915f01da056417586e101d11f1e768880b0eda20243f783c50b0a1434806852d0df61b9438f91a30ce61f1a114c3df17fa30e476888071012102413e87a7019a03048af82291246307a114c9f304522e3253cc9df082a) (ReplayFast.packedGroup 6 0x19c45a844c981761324349828f1bb913263bb86c887730f1400d8a9915960f741fe88071dea2bf435d867683f7139c2718441097600820d0c7a7289a07c42cd84c883174e8c0d0401b80360fec059818b03f608f611e86a10d4e256c1ad86ef115d08f6a1f926305ae1bd4360841a83f70f140fd83df07f60ff440388091dca1e9c11e83798ba2161428683ad02b207d42ca81ff02ee0de21d6c50d0a5a26444af423d95c62b5c1c68307047a0b0c379843f02b23d621bcd00d0e12256c12dc6f30f9107ee4c387110d7e1b0412d830f03f60b5c28986a712b5096e1ef91cf100e3b9412d82010b92320457e425b87be473c4038ee501da320412d4365844603b41fb867322ea09b434982450702136c18294110e75096e4c386c10d7e1c447d085d115fa17240ff850d021205dc2c18569215a3da4448895a8317006c1fd80b3078a096c0c589230fe9062e1ef83fd100e3b940c582010b3e172441a8c39098a2ff218fcae31596131456b418b87be0ff4405876d10121fbc40387f70ba21fd42ed88350ef61ef418385850a1a0b0c0ac8163276214b437291a3063e08ac07f84c50e52062a18fcbfd0b9226e40bb900d0df64d3c5fa42c38fde1e9c0fa81f106460c9c2cd828f051a0c7a12dc01b19021fd2001c65100061c1a0ecc6ef10fa09047c28fab04aa07ea047c83d02ee136c4189453114e42b4120407783c615ac39187250df61b941c083ab0e7500ce1f9815903b246dc1d583ad0dca0bbc399873d09b607441bc401b878a01dc019808f02a60f7c1fd80b307fa201c4068ee5110607fc0fc8fe526561ddc00d408f811e0fec0598153137205dc1c587770c06089633e8e08826f514c35f86c1104e090416181090a1e3f7c3a1873b0a5e0ee4269403380ee0fec05983c500660f541ef83fd100e20344058ee511061db4112815303fe05dc12d9017026e1bd443e425b95fe23145544225900e3b941ef87f5070a08940bb815303fd089618783d507e64e94947800504b500ce0a983df078a0ff4019930c82a7171c29c403387be0d941e283fd100e3b9443480ed10161db44068883105e1f4c40487a700ee05dc02b8153006630844cc8c1f16e2062407d91750ce61a4c51e86e50e66136c122826d044a0a3c3ad81f111731e3c0b2403381da0eac0bb83fb01660fcc45c8033171e1ddc8ba822304da1a4c122926309b60e043878548806703b41d5817707f602cc1f988b9006619cc1118a3d04da1b9412284db0702230c3994033831203b402b8177024a253c5c680fb0eee28f4372927b107a19f45c384db0ae6112483a847908f63694019808291732aa41c9867304463fa4122826c82a70f7c1e283fd10161db4406888302a623c2434d267040214e62e48c6282a70f7c1e283fd10161db440688830fa620243f787d7100e3b941fd80b3069a14e443489fb18c62e3c3bb85c903b2088c138820102c60574028904701f6054a43ec8271f560872434c7770fbf28f4372801b0e751dde335887d28f514e61c99453047b2aa411e8f3c86cb20d41ef83c507fa201c772836503fe171c471436587be0f141fe88071dca238c93383fb07be0f141fe836502ee1dec02b85db11c60eac40687d307e601dc092853902c600c43bb81dd0ce6088c1368271048a02141c0857321a514e617d81dd0ce636548978d9a86cb0fec05983df078a0ff440687d3100e3b9409288e30b8e499ca2981ff00ae062429c81630bb61dec3af877905f608f40ee867304463d0c1b282708ef703ec07c8bfc8bb7260496489f28a730f7c1fe88090fde1f5c0ec81dd96da4b245c6407787be0f1403b81dd239e07e40ac83df100e202477287a7117207fc0b88fe483bb01dc1ef83c507fa201c772832502b220243d388b903fe0fec1c581dd04460cce8998dc6864b301c9288c2083bb2e3c0c78b7483b327f477f91b6811f2bfc2ed8ae280ef0f7c8e78077078a05641fd80b306660f5440487a7100e3b941ef88b9040207fc1d680ed2266023c0bb880d11061f4c1d581250a7207740ec832518422dc40f8867322ea02ec3bd828f028636e47c68dce864b05dc07683ab07e61dec1c0802f048a21a4192477b8e1e230c1b3926309b6152229cd1950a71023e1fd8ad71552088c1c98dc680ef0ccc1d683fb01660f7c3fa91cf07be238c2e388071dca07fc0bb820101da0fec46a8539011e43e41b3807705f6455c27c81468a7305a410980db15e10cce1ef91cf101a220c199817126561a4c3bd4333878a0fec05988090fde202c3b688071dca0f7c0ac87a7117208040ff8333101a220c09287df226614e4478cc2116e2231633991751dfe28f229cc7ef0f4e0564418802f118a07740ec83250446373438b91b6864b015c5c7894f171a062429c80fb03e20c9468f48c5805e05dc6e388c5044614fc5c747df8fde056456b87df0e761b948db8aa8866720d43fa88e302b20fec19988d491c72ffc9648c6291ab00bc0bb853f0a7223140ee82fb1be52316701907506f90cce1fd882711861cec37286e1236e28f4199836705f6104c5b643338666382a461c6a10d4e087245cc59503e921365a092e116b921065f292c9187120e65ab8c3507fa201c77294071f3d20d65ec92c9183d20c64138fab28a60872401c6a705ad1fd657e92c915951f7e3f787d70d2627f455447879e2a)) (q (ReplayFast.packedGroup 6 0x1d0407e82c901da040c78b81770392057c0ad875f0ece1f2c16385430b46142c1868764858f1aec793901e842f0ff4404880b0f3a1fbc4038f531dea0d340b08465058602fc06583a3042e0c241638bff18c61d040768f1702ee06a433d81c70ad6331403c84f906e10b1e4ab85950b32058416383818aee19ea163c17703063c5c3af876901da1f2c1638bfd0aee0e0437d853f0e150b1e7f89335058e1ae446791b704a10c2e1e2830b17f2044c73d8c6103d63c5c0bb8577080a202440587d70f3a1db433d81c911ca306c0ac943f07aa0c3c6a58fa904e6108a185c3dd1f72201c404880b24063bd43eb879d18c215dc0838f1702ee19ec0e48c1b02b20c3c9958a111f51041e076874118bd000e00d813b0006041c185433382c20c1c161430b837a0fec1e2830b066608f47f281b513290cce95b883886174adc0de83fb078a0e341fe88071dca0ccc59a830b160d0cce0de83fb071a18fc3e3830b82c2088c1998d8e82f3306c61a816128a20c1c18541078006006c09d83ef078a041c1ea830f02f208f42628b5d0aee10147d4880910164cac37b94530fae1e7434986a1118642b402e8b0704aa135c4598d4b02ee09cc0e481590845131611e83df239e0f7c403880d1dca220c7af932b09922e3a0bccb5707be4bb41fe8c61101a4cac4c388830d261ac436486731711041e0de83c5024a05e44978b3516b610144068883020e2d742e889870e22143435886bf0d82160c9b68b50820f1014405879d10121fbc4038f53281a16542cc89a3019602fc0b082bd037a15dc33d8177030605ec3b487630f06041c262839d06ca0c9a262c40510120fbc1fd82c3060a0e0437d91d8870310144038f53113e0d9635984f082f30f141c081bd07be0ff40bc88070ba2261c3888ee50d7e1b041b28c1f0b92143410081ff0b0603b40bb920f1ed20c5a1b2c3df07fa201c772880907de06f41fd816112ae0b0c2ca830503fe05dc8ec4179878a0e040a983fb07be06f41fe8675100e202440680bf01963b943f787d311063d7c10081ff18c627ec080817702f21d6c40a894301da30842628365171d131646188310e7a1cfc93184db05f20d9c30d843f086e38021c0c3ef16ae306c0b083df28a2255c40388090b2a3b9416181ff1ebe0c140bb8c610ba23e844c387110a1a263c4ce94768007006c1e2800325560e041fe880d1106131499586930fb9131695583fd10121f5c3d388071dca1ef49958fa902fe3e7c2ca859f0b9207d45fe815906a60c145084381a556171c1c08b271682255c2cd84c487034aaca2888071dca255c2ca8f9f10810c2e16188088007006c1e2813b00060c3c528880d11060c2c4c385190d624cac37b8693274651ec364430b87f62944405879d101a220c40487d7100e3bd4772830b07022c9c5ae8b5b07ba09d43a0932b1f5203b434984231216056405d872887034bb4471430b96ae1cd463040038036171c1f9834d078a169c29985d1130e1c44358802f14a2201c4048ee51dea0584a0689a30b2a166c05f80cb070224bc5938b5b07ba09d478d874102060b24185830900050e061ef81ff058605dc286830507021c1e2b4899d1ed1169e00d813b078a169c28c45c7906a2cd22d3ca510b4e171c403880d1016058405d8ef511061e743838b2716ba2d6c1ee874101da1ca6289857711f2050a383cc9511c519d61e285c79346169e59a92ed184114665ab851917f107661c28045861e01141ea83f70dea07622a4c4f90b1e0dc621c9200862f0fdc18b83ab09b60e044618538862f0fdca29887d062e35a218fd2ab239e201c77a87f704ee1d045ff8be523162f6213bcc631872462c60f419f8ae622c2019c0510105006e00d83fb01660f1418f85a7199e00cc95b8b41033e08f43838b5c833f333c95b91cf10122d0459a8307058605640cf8b5d0b0a0eb20cfcb3516824adc1fd8705119a19dc0bb8b5100ef0e2c301403380360c7c2d38c8100360c7c2d3894b063e0f1400d85a7199e0fec0598b35080a2024406880b0fae1fbc3e988830eda00cc0868111042601dc1b8819700420254220804b235e07ec98e81390dba075c6f54077822204341098ccf125e0fdc5838777044609b4138824500f2014c0cf869300ed067e11193f9279646a44fe827904ee1ba4104403380360fec059831f0b4e333c59a8405101a220c3e988090fde1f5c5ae8b5b160e1ddc111826d00660dc40cb819f099207ec27c8b51225a19f42248e268067091426480330a72136ca29813710fa229a29cd263107a152437986c106fd132634991748773175435086a711860be480d82410e5642b218fc01b07720c7c491801b07720c7ca5785392556006c1fd80b3078a132218fcacb15320f748e7880d11060c7c57e86bb0ce908be9e586c90cde08ba18fc3fb24060c7c1c68c9e8773006c1fd80b3078a171c1dc894b0e5217541fc9099202a042c12786f71e724c9487c4729a5562d745a087078e0a19dc9578b508cef15cc4b145db8d420a22050c6070141171e00d83fb01660f141dc853925560ff44038ef50b8e4aac84c901501da05dc2ed865197b21d0460f45dba556176c3a08bff13b22f922edcc6313b230e22e3d2ab099313241fe45398772006c97a8b27078a0fec05989a7099320244068883164e2cd45ad81a10d761324289c4f90bc6) (ReplayFast.packedGroup 6 0xf540018aed1696046c62692c917de08f462781810aee0f2c5bf86f728a64cac43e86a11fbe090402e875104aa16ac459809f047e0d240ac81cf039234443cd867d0f4e13e49a58fa28237000c08d415f8006057c0d48bbd16322aec5d384510cce16f45e586e503562ecc13b8f9e835705841e486670dca1d540d5801b173906ae7ce8e630f660e8c67341a9800606a40d58c11166a2b5c60384350cce308419286e50f6a1db486141ab835610d433386e5044e2a645a0816110b21e8442642278cce1b9421a822f0586089c12442c38c5630ec13bc7b30fde2162124cc391efe318a117caff1efe2b8a0d5caed169630ac0bf8161071a4fbc45d41a982be000c0d48c110eaa006c2e341a982be000c1e381a907a21d548e386670d261b94a0a81ab15322c1c0b0822306521fcc3ec829304ea006c59341ab8cce1b943aa91c70d2610d40d5801b02c20f1c47181dd04460ca43f687f31dca1f647af839f052506ae3aa87f503562aa20d4c3c715da2d2c0b0821717de31342e48227189e17444c387110d7e1b040d4822f02ee3b140e4839d0f361e7c28687a70fde220c2c181f10646310c1479320845f261c38882d91c49089e2e48161078e06042bb9095010e07241ce85970f321e6c3cf8ee510861e9c3f7888323f215142a181f106460c9c274828f0e2a1b2a10bd2c9189906ae17a8e66835315f44328c4282bf000c254815f177a2f1c58c8ba71eca16ec8aa87a51dca3e7c5d9944f179a06042bb808682bf12a400181a902be046c3aa83ed03560f2c10b8c5f186a17241f18f9f06661eca10bc5bb140e299461c85d107c605fc8ea848882bf06a40af81ab95222d5a0d4cc1b140e307a0afc3f30006046c1e88755282a04ec17a815f17123d0c0bcce550cad057e34e91bd019e281c3d58b8d0fb2184a09dca830a31046e6248107940e313207dc2c51891023e1ed9298803714e441e86a10d4e1bb4120837e8007006c6678003011e006c09d8bc7078a2c645d983db0d323d949bf8bcd2532201c4048abb1dca1e9c1bc408f803604ec0018bc7011e2f2c0898e7b179a171408d8abb1e2e05dc0d481a50aee036c1dc932b03f62e9c27c867b010e2f043cc859708924b9a047c0031632006c09d8bc7078a023c5d381d9047a2aec9768bcc811f000c09d8bc700362c647b283df078a10044dc880702ee3b9410080ed011e2aec9768bcd0ba21c442868707062d023e001813b178e006c1e28b1907be10045e58f65100e3b9410080fb020203b4405876d101a1f4c4dc8967024a32045e68b650eee062451e86e5011e0914136822706421d6c86f93488037000c0838bb3173a0f7409d8bc7078a006c55d83fd100e202440687f70fde220c0bc8ba726561a4c0af8bca82f30f74183885922921b945e693a317820ecc5e5401b820e006c0018bb3173a0f741e294af213240545e68bcb01da05dc1bb401b80060f1458c801b1739041e001813b178e2e741ee83c5020e2aec0bc8ba707aa0ffc403880d1dca220c9958bcb1f3a0ecc58c8bc124ba13e421c92bd216e13820bcc3dd12ce0584a288807101220344058ee51dea1e9c441879d03e202ec9f08b1924062f345e5857707661aec33d81cd178205dc0c1817b004613e421c8f1709ce03b434982cd266a0b2c1d1827b27f212d43c34107973a0f741e292f516320924201401b87862f2a001c003199e006a01fc4b90211006e083800307f2175410b801b02f200fc0d583d503d6042c087932b1efa4af426784d5009a27220d5c3f90baa07ac78b81ab034e036c9958f7d0976133c026884683971bdc9d1403f878a00fc80a404d8dee05cc2208f32807f0fe40f581bd252a341c0bb92ab07fa202c3ce880d110620243eb88070fee3bd41ea831b26561a4c3508289077a2724182804d007e2ffc631815f8d761b3201fd2ab0aee45240e48be5135e30e40af815b04ea1aec7f89175045e03f401f4179820e085c955800300360f141fe88071dea05e413b80ed0ca2072c80a4277a5560ff44038ef51e2e072c5ec8c07183e1aec4f78b70839705dc95583fd1012202c3ce81eb02c219ec16181c70ad615f41838079186213e421c8455094d05e695583fd101204940bc8c3b066630820bcd2ab07fa201c77a817902ee061478b8be5187203b43a04179a5560ff440387f704ee202c3ce8ef50aee0c7c33d81c90396013c4cc8bd9180e057c0ad86bb01fa1c143af89ef0cee3f52083c0030baa085c95581eb00360f1409d8c3517f209d40bc89a7100e20244058ef50fee1f5c3ce81071e2e4cac7d490630592318428685b5205a1a1c93986af0aae4872164d2e1229205641828422842f000c6678216858f50fc16b86f50d820be210bc0030baa04ec00d830b078a085c050840507aa17540f58d4b257a40540d681a528a64cac350805d118649cc32f83f10f821bdc0d480db02ee09cc3ea830f07f6202440587d70f3a108c0ac851b1fde071c41282c705f63a4462d42c790161e7440487d703d60f546a582730faa0c3c0bb932b084605649eb4217842e0e741ee898117b20584a0689a3080a16642ca80bf0196201c404880b24063d4c3f7879d17fa2ffc19385770cf605dc0c1817b1e2e1da40768364842f480c1fe880b0f3a2034441880710863bd4404834d042e26645ec8c21183e09d42bb85c50d76))) (q (q (ReplayFast.packedGroup 6 0x125c1ce92b722fe07ac089806704420adc06982b081f7061c001400d81f600345f78c490166000c61585bb037a0e34608816107920c1c1f081bd07ae07d43d287a90fee1fc48a48859189e1b94286873b0d461aa41ad81230f9e05dc779856b010d048e5a5817f193e0d4a006c0fb001a048a0a9c9ab0b69048e1d28bd8801b03ec05992ab02a6048c0bd83c11f72202c3ce880703d606f41c6800304c600342869493135605840f583f900064a7c18285d501660f040de83d70f0e1b9439d8611202a001c08581771ff2060a006c3c101663ee4405879d100e4aac0b082630baa0fe405981bd202a069c6839295001a363a0d3c177016606f46838ff902c2060e0598003038e32346b38d99057e29343ff8d9f04d2069a0bdc49716ad054e0e48bf881f703ec0a98bef189231345a586bb240615fc62785c50451054e05980fb02a6279462f8c1b17f22d5c35d816107ba268c202940d100e202c2cc85951dea3d4c3ce920318c215dc33d81cd02ee060c0bd80231e2e03b427a82cd266a113429f827b096a227a0a9c0b302a62f642dd940c82a703ec0a98c1f166a1aec90184051842201c2e2868e82a70f7430b40fb81f6048e05983df02a6048c0e4c49717b1048e09183df092d054e0fc8c5f18362fe41e083c28247105460f40b38166072400186ad0ee21d54576932b00060f5c35680dd12021dc43aa8bef0246313435d8c2b00060e2c5bf82470ce639fc4da8fc10a75048e4a580030ee21d5497a8c8100060f5c35680dd12022fbc5a583e5189a04140a98c4f0d763ca43728b7f0ce6048c15c8273059a1f8c3f3876d0f7228f4101412381ba436c863833f000e00144a3931d0a56048c8778d788167000c2aa80b28393089c11782170476000c356932b213240540ca8773012a042c2ea800307f24dcca5783d70d5a037448082631e5207ac889931904c21f040e48213088213e409c931d0a561c6c0eb825f1a662e1a130c6c3143908ee1e2800307ae1ab406e890115fa2b2c13b8fb8844f08bc10b800307ae03743568901078a099c00183d701ba1ab44808227078a000c1eb80dd0d5a240411d8bfd11d2172437089b902ee0982161c03121bd09862e882608477000c356932b078a000c1eb80dd0d5a240479486e5256e08ec2e887bd11320f0c4038809183e3b943f783070b0e07fc0bb826184c24032117c22f042e000c97a818715960f147dc800325ea061c56586ad15fa09de406888307662bcc124c4f9049108be1178003030e32041138a98845f085c00181870d5a0f141178267964e2d6c1ee8403101a220c1d9851316a2092621c90d4845f000c0c38f290dca089c1248bff02a60f141178a508493000c79486e5047721dc0a983c518c63ee4117c9b910161db43bb8a3c844f0f7c1e28afd249a2b2a10bc3fb01650776086920a83b316144c64157862a05a40ab411b830a046a0e4c0db03f5069e5b8830716e9057e04d813b8b1e07a2083c573229502861e5869d019e240c7aa91988007000c08380a1177a06ac050810700062ef40f58ccf0bda4264901838e8143041c05081ab014204ec08381eb199e17b4346838f21310286001813b020e02841e581bd01660f540f594af0baa0fe466792f521321f546268c4f17de30ac07686bb0e0a09d41f0802f080e1cf49408cb7253a0ef2050c0030276041c0f585d507f20f2c6679099202a4dcc5f7810b04ea34fc62480a102be069c10c80db26563df4267804c835b1cf4a1c824082bf2fbc61583e107f22bb41ea81eb189e31342e2932b0d42057c18283d882bf1c140c2857722921fe43fe87651092168c2a240a180060fe42ea8aed07aa07ac92e830f257a405405081ad189e1bdc99594530aee1a84461805d051249cc3e080070cc22dfc17d823f0692146c133413b820e04ec0af81ab883a42620afc1070276000c6088ccf00060f1c0838bef04ea2fbca57909925ea05b46268c4f01da30ac35d83070e0a0f84017911b0e7a32da09dc13b13d2041c09d92030bd904ee0018c110726057c5bf411b82c215dc97087050b8a021c1ac8798820f046c0018bbd020e4f3408d8ba7020e000c5de8b1923660e1c5d98f7f086a2f3208dc11b0276041c00193cd1695046e09d81070236466c00181bd0166076411e8c2b189e494438287b50eda4abc0cf8c42823704ec08393cd023506a66e88faf1b9d04ee083800302762d2c59a81a9164e0bd40d58b0683532cd458386730446057c1c38b41060e091c1f0826d0fa23bd43fb89ef06aa1ac447f413b820e04ec8ce81a8835719cc0d59412835306f400180b3182206a46158f7f189e062e2c2850d04b6174420d895b0e121bb40c541a9800630445bf8223035106ae8978df48353000c5bf8673037a02cc640801b189a313c0d4872f0e5a06ac621867d0892373c7138e59047506ae27c858f258906a68cf94531b9e19e433e8659013613e42c78439094d057e1118673256104ee08d83d10eaa0fb42e3813b03ba505439c86730446373c35386568237000c10b8bee820f000c0af81071a5a2ef2083c15f1a5a046c0af800315da2d2c61583e302fe06a45f78107189208f462681530c76313c3da85770e0a4254422832b02b2151c28486f7089214bc21c8c42820f000c08341a98006085c5a5411b82be0c3c08d83830a99046e0af830f07e6) (ReplayFast.packedGroup 6 0x4cc56785b9181a27d476b42338b7216fc2ef8861110615bc3c4885b1ea603dc35d89030a0e0a5c79386cf0d9a13c47e280c30242022430e84b705d905fe5cf91ed1819053e099817f06164f340a7422586d6426c939414fa02a4264085824f012a0fe42ea937302ce06540bb80ed250a098c8fa82bb07a6053c11990a505061bfc99282bf044a10f415b42bba02a4264085824f012a0fe42ea937302ce05dc076928504c647d40f5831107aa0ef415d9325057e0cd41968225116e0ada112cd2b0b7208945bd42bba50a0fe48fa909901da098c80a810b049e17549b98167012a05dc0f4856b0b720bec15d899f044b17045be822516e50c4684c85d507f24a04884840724e50c2e0bf93cd026605fca57807d0b7e15bc99586931fae21844418c6f22ea1aec5bd428187a60e1414042ed90ea1a7a16cca6d10de2ee20bfc13302fe0bb450d82d8857f17541fc9035057e49ca16cc2ed05b24264076830b04b22ba4575856f0d760aac443830d9e4e2a7a185c2ed06134d0400f42ed85da17b4176830b04b240540bb9099021603b42ea83f903d62ba45588aeb0b7215bc05086bb15ce17641ea830910b6352c8d69109264d0c2e176801f2132042c80a85d507f207ac1ea83092656176c6a5430987aa4dcc0f58d0713164af44e442ed82e6083216cd341041909862ea83f903d603ac80d8261083d0b262d787590a5d0b162b593a111490afe3e0905285070fe40f580eb2036427432e82830e890aee5bd936f184d0ade2b7942a855720fc41b8ee30bb10a5e07b878d1f7909de2e089ea84cf1aec63741338266099c2dc864317a9099e0998277295e0f740e4826684ef04cc0e483c507ba15645694267838e307210dc441087e0d3a0e4c5c1124904ce09981c9043616e413394af28764ea45fb88db17f5099e106801f04762b245628ff310ba217c43387a70eda20442418ed51da20f4c0ac8abf061e228c1a486e51f6e2a7210dc21b250a426480a82630216093c04a90150baa0fe437b92af1e72110438d81d70cfa18d44958b6a843705cc11d943b043508ee2bd856f159105ce2e981eb02e64cac2678f7c843716e42ee8ff30b822fea0e4c13304ee426480a817701da4bd4a5783dd0b720f142008807101e20fc9d48ed7186e086c5c5417387aa17541fc81eb0dee4caca298f7d04ce4e8c11d86a1097605cc242835b039109de1ee8297041a007c155827704b2182213bc1eb07aa352c00f8a5b04ed0aaea1e801f041a16e41ee856b0ade2bdc5708ed11d72510c40481590f2d0a861ee8608852f0f141ee9459078a16e42bd8579080a202440787a7107e07dc05d8ed70ad62bbc37b88248503228c8584277841a15bc9c88fe315ed099e37b932b0a1a134c7ac42619efa12e4176425f89f2043c3b980db087509662df875c847717540f58f7d097612e4286860b06b6204c2a989e302e601aa10cc28115e1072642382190ad214543b941338266072411d822f172109262c78968847704cc0e48a4323da2f520e4c133039208ec1e285b907f2292c2e08f9924c21b8a11dc133039217dc50441c982660724117d455042107261fd81c9124608a6a2a807c8393085c0e44227a7fa3c5a10bd09901da241a0e4c5f7155504ce0e481330b720f1410b8a58826707241e281331f720844407856f107e3fca112c6bb0e0a278210bc5c10c45080e2b7807c839f06ec108417b83d605ea0e4c17f07ba0fec491807d038f16fc0d341bb8b7e06be1ee81a78ade18220c1c3c51f7105fe1ea81eb07f2175480a836f21324a5c92e80b71efa4a520bdc3f90baa0a5c80a41338b720f1476e8fb9101e20fc099416b8b72510a099ced71745048e18383e10265046608287408167139c271843f0e9102661d58fd08013002400281ba812f04e484c40919b22362c0e18d0c803b35246a3846b1a89003604b80910041000e001800d1d8e000c00686ad26560072016d1c5250e050a00ec0b3037a0e4c001800d0d5a0924a3d8224801b00740018a1b005a003437b80b3037a02641c88123003a0fe4001800d02320c440b582330ef905ae05981bd003a026409183910baa0fe4001800d07ae13dc1a192d90ed60cbc9b9814e8247007405981bd0006003404c86f72656205c0b9841881330074001800d07ae298a016c003117a007600e85550005007605981bd01320e44091800d0636000c1458deb0dee4cac70786a30d520a9c155835b1b8e3554017802d0039048e0da890c82330f5c37b932b11ae0d0a07dc5ad0dbe492204cc0b3037a0fcc006830f00060f5c07d812307760a0437b932b05760a8404c90ad0692243c0b9816b0042096445981af039e04640a041238006326405440fb8006003407d829d265503ee001800d07e602a42d68a4d19621bdc9958cb9057603a638a802e81a7341c7fc400d8006155400680e9189216ec60880fb18560c1c00182f304fe02cc1eb83f7189a45548bf811b0f4a088462793df0562034c5a540e9801a03ec05981bd00060bcc13f83d702460f6c0bd8c1b183e3b441e285bb081220243e380bb0f4e20cc59a89011932457c0898067117a056415b93f501d105ee00683f700060bcc13f817b02263c5c1728177048a23020bdc30707b600341fb80b300060bcc13f945102f64f7c403412380060bcc13f80b3037a0f5c6038c350b76)) (q (ReplayFast.packedGroup 6 0x164c6f9414789f200340a381490222036a1b8c4f91f450d962df8480869f17ec2fe8802813b3ea418d800f013a08f42b783be813b34b4181932b0d420f54a2986f70636003c1fb8045193202744618d4b284e06b4142805d04aa22cc79182e8813b0d841df8d2d07aa514c04e42d18bae251204ec6f7265616fc18d800f07ee01141c8854d05a2081c076806d2042027449a823f1ffa0d3c2f0885b1dca47e42dc855b16050d8618d823d001d0d669ad885c86ab007c106826f00fe0cb632d8ab88657347c71d84751c310b4e1fa81eb022a045c17089c8841f083c6a0409d813a0d849ae42c9945e2bd2163c6f9065a2562143c3f503d60edc47e8206836f2a8c8de8a9a82ab0f2c2dc81f4808b011418d9355001d03be120850f06a9011684c831b001e055402281130bae140c08b832b0a660fd40f5899701de0c0a0aac0450636003c84c81130bae4e2a022c1550baa0f54195853303d60c6c0079099008a0e4449c828705c20b1c35382f8808b405408b83d507ea07ac3dd8045286a06da103c3b7062609041734155a02a0cac299831b001e0fd40f581552132045408b82d3079a27241f38d0682ab0c6c0079099022e081c1e6832b0a660fd42eb84111dc237840db86f7059205521aac73d288a09021a9c3b70c31086e28681eb292612e410d42e385c64cec95a432b8b960caa1a7ca05120e2a6a19fc2f304fe0f4c91a433380e60892197c28515e10cae195831b199e003a195c07d0636003c11e820c865325dc891432789264942007cd2d001d0c96547925115b1003e0998029062e003c0dd85b9151e0a263d68ae8801f0c2400741b38b720ed2007c133062e00a40d982fb001e0bec29981b507ca16fc1448dab031e069c56c4289830236aa0d9c133062e00a419282fb001f0fcc18783d50a6632649958d4b0d124a041448d6d001e005c0d98327104e230c209836712dd0c9e6d5802f116614fc8738dee864b00a409983170a6606d4193832505f636aa193c5bf035e2a3a192c5bf0ae20a84436431f882a2bea18bcd2d004d0bb625f80e70bae140c6b280c71432246c210426f803e2bda0e5c01f152d009e01482ed004e072c0e983e50b8616e44e283c51d72100c40388091dca1e9c1008ed3286603e407f814b005605943c789ed0eb5072e2dc87ad189501fe00f8aea804f0bb44fc802905da01fc0e585b90f5a0c5c0138028848f232461e4027841a16e42e185dd10c2220c3e983e523be03e474387ad037a049462289c3084218946138b7b0ce6091c136802704dd072e2dc81cb0f5a0c5e49184a0839716e42e185dd10c2220c188932b03961a4c9908c3e862347947ce42ed826600a41768b4903922d62185c159275d0bb60998029124608341768405101e20fc0e589d30bc10bb6547857b26561a4c1338b4685772bdc8948aea80ff01f421282ff0ba232642eb932b1efa01fc6f842838ade3e920b9c66f135900a6051828317a216e409980a3163600a415d93a910b63b9492881728577028c21a8bd6850704cc05189f9163508ee435887b0d7905ce3368bce814700a49e680a282db059c0f440a3805204cc0b681730146170c2b7817b0af22fcc957912917ed05ee2b78bec814704cc0b681730b86028c0148bed02f63fca0f9c7a7098613040fb839b0fd5064e0c7832a82f7216c772925112962f6a0b9cb1d28aa2c920b6c9230051053e339827081470f7c304405b8ae2028a014c02902da2f5c0148abd02662c6c02d8bcf0af615740a787550cce471c34986370d4241cc1bf416d886a053e0148abd0bee2f42051c0a32239051676b8b228163063c74b40299a5a00a2051c7b11f79016e0c0857b11dd00a609980290146083402d801f15922b142df912881474d0417d932b0d42326405189f91381028e1ea8b1d158215ec2dc945f17b6352c0589281051205140a08007001e13e40514029826600a49a0805b003e2b145448193141100a6099802902da0bfc1ea86f72656053c6fd416d8a6608ea0a7c5d702660bfc29985bf1be60a0c2c9801f08c612fc21c94530d4237b4314842f1036222437586d30dfa0174017870f036a36aca2a886c805301f417f8df1041a175c0148df303962732014c4bf023e14146b68463093e121c24e84911a2a37bc6fa8ded009e1914014413382e605ec099814f03e605b45e841f383e60fac79a82f703550a5e3728f3283e70fe42ea93732132042c0b394af17da15bc9428bdb0e0a16fc80a817717d616e42ec885b10861514083850917ce1bdc2c7852c82f7053c099817302f62f448668bd70b7207cc42f876d0ade2d9c97a8bcf05031c148c341f38ade3ef45ea417ba79a291c14b8be9018e16dc0bd82110b7e15bc7eb885b10ba1fdc3d381f703e60e541cb815905022f6c38291e301da3c5c0bb835682f705ec5ca42978b960aec0bdc217148d05ce0a7813302f605cc2e58bd082e705cc14b805a82e7172c0b942bba6822e520b9c5b902e62fb49d4886111064cac349917516d105ee2e5814f0266291c5e88ac10af60aec03e85bf23e205ec5ca42bb9582291ca30885d0f4e10948ff8b9480b72b0402d8be8850728248f88aaa829f04cc0a78283057605b63aa816c857740540bb909901da4bd4a578c0f180230342df856f0e0a1aec2dc89e0852f08343aa89408507172c2ea83f9029e) (q (ReplayFast.packedGroup 6 0x7860d68ccf01b604cc0d585bf03c22e542b7899283c316e42df81e102f61e440ee40dba5ea40540ca85bf199e426406d81e9124a16e40d585bf01da309c2b786bb0bb20aac42d88871ea61b347e2869304be308a0f4cbe10b9616e43218bda81b7333c84c80ed202a05dc09981e101b607a40d5820187c20c1c2df8bb90ade1c1435d835705561ff20f4c5cb1729036e667901502ee04cc06d812387c20c1c2df856f0e0a048c1ab85a31e91036e0d68ccf07f217549b9909901da40540bb81950266042c1278213012a110406d804b03c208840d58133079216e418385bf17d605ec38285d910b6217442f87f7235a1f5c3b683570e460e7c362829283c316fc2dc8d09105506b68fd810f0216084c0ce85850c2a06b20efc58f095507765f48beb019e289a0eac809105506b6286894882e306ac03e416582fe294a050cc4b0b8202820a5cc2918960f8435d82ab0fce1d045dd40d58ce62a9a031c69d123a1762004c5b90636002418b856f01aa4cac349831b001a018c00483170b7e04cc05185dd10ba218443387a71106204469689a724ee2d1495793211685035618d800d1296018c00483170a6604cc0ee81ac80c70c6c00483170b7215bc18d800d1a5a252c00480a307ca0c5c2df8533037a477c2ee8e8701f2216c42e8867031e3b943d3881100c6269c06a944d0196052a031c00d12960c6c004831701460f942dc8e87031e477c0828bae80a315bc9cb403b84061822004c03b02ca018c006894b1246077499586f707aa00240b881d50ad60144a2a8b3e83bb2c5c586856f0b7e264a031c165001a00ec004919b161e00348cd85b9024a252c4918b3716921c142b793a900c6217c957876d033e2d0a0d6cd2d161d0596006894b02ca06b4006800902e20f5437b932b03aa15ac92741d587ee14c429691150c7216a42d8850f284a0d2412087510c1a23f4357845901723ce408889ce82cb00344a585b9001a00248cd81ad0326170c2ef8861110621743d3885b1dca4cac34985c3063600340de83cb03ee07d406580bf02960f8c49e414b840207fc02b814b02ca1e3c3ad89a1031e272a0d6c9230019064e5d48327177502c65d480b11775018e006949d168a466c51140518796116a004c00d00120f5402881711f524cac37b9121068e50941a481df21420ec4298935f007a18e403192af035a418c46941918b8647aa028c30f070a03249dd4009801a248c00440259752239c5dc4009801a00241c4807d0ade00341c4807d0b7e0e140129455032634c2012cfa92656428464c8171071201f41c281bd063637cc6c68d152066163c0128dab029601440b2878f0f261e5440d81910e0a00bc39f860d254a3cfc3578df5205e37b428b84d283270f8c0c781930b2e3a1a0b6c0f5120905ae6a08eb71cd503261879389008a059a004c00d00760324491817126561bdc0f08347001246d2064c00d061e4e241ea804502ce126c37791b3061e00349c4804502ce4bec1f78303193229544ac82550e1e424a022c1ef146900ee667800d019201942ea83f518f6011484c811502ce0f540b583d5022a01941fa82e327760c0c4e7820700761bd41a340e783aa4052064d099001a248c08b800d022a059c06481dd008a05b4171830307aa0fd40f581e924e60b841698335077a081c1a780e70886012a0f4c00d008a032408b8225022a059c0ee830307aa1bec9529035050e01f418185d703d208fe28282398ade3a6a0f4c07d095644541a486e522b2217c3b6856f0e4105b684c8115022e05b20eec30f03360e149c48f1703d204540b340c9801a426408b811502ce17541fa9325008a0f5449180c906820d1c18986f5048249cc1818286819300342ea83f5264a0f54064816b861e0b7a064c045001a0f5484c8117022a059c2ea83f5264a15ac171830301921b9437a86ef0bc2090442f92730eda4c02064c3f503d6284c1a289c90472081a04ec9bb14d501160d5800d801a0c6c00780c9123e003418d800f01920bcc13f8747041a072c12c816b03ba072c022809c82d708340ee81cb0575032618d800f001a175c11f816b01923c220b5c1cb001a084402282570b7e02762dc93a910b6219c7728811064a269404e816a84af003418d800f138e0bc413f83e9193249e41e992a7066a0ac402286d7279108fe9a0800c83bb003418d9385001d072e184800c829308342b781ca828f2b748de8aae82632a4c2108a8681df05640aa40d582aa2ea2006cd2d001a16e41aa85bf01aa03a6202880f107e4ea206ac01f1562007c5738a9f21721a7448e409d87be0f8c56c400d801a3ea2039c929095e19e4318862f2589003604e80450636003c00683ef061e0f5499586f728a608f41b286a1118606b4a138d6900ba16a42d58255058a22cc04f823f069205647f380730cd219f41b880bb009b16e48f7400d8636003c04e80b9008a175c06a83f707aa4cac37b9453047a1a840d681b5209a03a41c8854d076e0c4c02e800d0b263ce401081112719003605c84f9001a0444098804d0041003605c800d09f20bbc0a1825701b503a602281b5209a0c6c00780b90bae051c2c9867d072219fa06ac31b001e027405c80450bae0bd41b081b5209a051c45285930cfa03bc71d86f9254a03a471e40b9850a043425d80d5017103be17a83f7036a413407781dd028e) (ReplayFast.packedGroup 6 0x30fc07f867111961b3c36886b50d36233c2fc86fd0e3901ee10a8bea80ef01ec2dc81af0b860514004808501622edc5cf90b9079221743d381f502b215bc2bc8bbb048e3204a258e9702ee01da058c5c3084215bc6238c81184a00242dc85c30bbe3a5c42e81770af21e9c61e815502b201da042c07b0b7205140048085173e0f245dc8ed710ba1e9c0fb81f50176056411f85791769021603d81450ad616e40c582b7087213e42b78c4b1dae21743d3815504aa513203dc07b0b7206bc2e185dd10ba1e9c0a28009010a2edc5cf8e9302b202c46408bbb03d216e42e185dd10ba1e9c0048b9f11ee0304749895d10be1db44308883031a232c5b1814f8ce61c8c39287010d66233c34a86c681632edc2e185dd10be1db442e87a70162512c2c2850d0ba23a5c2968177032502162dc85c30bba217c3b6885d0f4e216c772949d02aa302c0ac819f184a3204623949d0b72170c2ee885d0f4e05540ae89bd289a02fc06588610fa604940de8c45031a1d7c3bc81ff08c602145bc8223029d07fea4e8214833f0f8c92881ff188e05dc2c2850d0ba214b40c9ca010ac501ee2dc81af0b86177442f876d10c220bc42e87a7028a002403d8b9f11ee3a4c05d8159047e2ed45dc83f70316064c5dd8671089211e4216819f0e4a1bec37293c1215a14bc353824124d901ee0d78145001216e42e185dd10ba1e9c0aa8159289a02ec11f80bf07962184441882f0fa61fbc42d8ee50316081c10e8c411896272c3388b7d044645d413886cf0d361a5c03d86b70411015e2dc85c30bba21743d3815502ba513405f80cb10be1db4430888307c63a5c48280570e4a1c8c46587670dd21b9c38186b310a61a5c363421d8b72170c2ee885d0f4e05540ac944d017608fc05f80cb079612fc42f876d10c2220c41787d30fde04940de8215138630fc5bd8671044645d40f7847d0d9e1a6c34b819f00f6192410442158b72170c2ee885d0f4e05540ae944d017e032c42f876d10c2220c41787d3031a08544db8b770ebe088c3398779010a09c210ac4490ce211e423d821d044607bc10a826c843b24fc041418d8202063414c4207831608fc6048c0d181e11249288671180211e42168b6f22ea1b3c34986b124c613949e085ab073106be0a2806b161e16e40d78203168a1d5c10e42038b722d1c76b885d0f4e05540ac856f0af22d249d88b42835f01ac0a281af04062c74050c06b0b722c3c0048b470142099c35d885d10c21a4c3d38883289a1b3c05d828f0ce2377427c8b42840701ac587949d00122cac2dc80a110ba218442f87a70fa620bc441876d02aa51340ac81630176080c11f8b428407062c5a48b47122a11243388479160607be11191750d9e3d5c13686970e46193421b86fd103906ae04d84f9105905460f78150828b27e4a1e81ab028a01ac10382031611081e0a2806b0cb62c84101c1c904050516035856f287616e40a28ed71d722d644b68950835750f4035800904ae06ac2dc820704be0f6c5868c810ade2c5a12fc06b04061efc76b420780d6196c10388ab190215bc5aa420780d6473c407883f040d095ea1e806b031615bc2b28b58840301aca1d820084ab056405d8f50847f163c427423980521eb4606421d961e2d14067845282330f947de88050231081e76b820396a6196c58a414587ba0512100ced71629075601481c9166106be587949d168906ae585865b165d05c63678f190e4502864cd85d8809710f4298913b009501ae0d58171035e0fe403581eb014242640ce850d1306353c411949282e307540b8843d05b507a622b8c4482e306bc84c80a10a1a0d2a050c06b0142175c28181af02e215bc71641d580d606bc05085d70a06426408a8117042626340b88303047102860d580a082974bdc9fd40a18246052c03581710012175c10082ff0406081c21c80a11e2e4ff46a78fed03aa230c98e84e504b612e410e41d587f207ac13081d50e5a07a2050c19b1cd2183495280a0840f175c11f42038b1e14146f84201a02a06bc0a5836b07f217540f5819b0332065430692a502a216bc16a87c1040210e42559099022a024a100c1af00d605c42b782d0835f01ac0d741e98a521cbc98e41e1a63a14aa0eac60d2842354201bd3fb09be00dc6a640a187f217540f58f3b252e0b5432e80a101d506be1fc85d50bae06b62c793252779069e79f884a829701ac00485d7029505462da84bb0db9052e80d927307f2175480a92f5032a052c94b8607063202820a5d01b24e60b6c36086bf02de1104084813724f614bc39785052471048e2c2850d0ba606742b0900d0cc607ac7be84b902124e8c294834b09a648fc1d4873a81b74f640a8852a816b1c140cf40a1897607ac77892f7016a159c9fd406b81b6333c97a81ad00d62f8c61b81c90b9630a2035c0db213203b40d6806b02460f840d5814b034e028462341a7a572072462e406b999e04cc06d90152132042c12783f90baa4dcc10981ad032a03b497a8123035601ac0a5cbbb03922f22035c3e1060e01ac2cf85c11e360754625406b924a052c2b582b709f201aa091c0db035a333c5fd856503562fb206dc0db25ea048c0d381ab0b7e07840d78ba883c316fc2b782a10fb630920d3c123199e036c97a8b9317c227745ef4123999e426480a813302ee03b40f081ab07c216fc09181a70401))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc01580bb10be1db4430882f10b63d4c7728025037a25cc5f5867119022254224818d08f211ec21681d717d21ab479484e50dca12c47db84ed0156020a0ebc15d0056217c3b6886111060304465814f0105040e2dc8579085503f601280950af216e40de812503ae2c7448a8b2b0ce21784640885b10ba21845a38b491ea61e9c41788830d76112447b8e931e4e3f3423d802b02ba03f4081808283af15e4a1e40958bae426480a94af0e364bd4085824f012a13fc15f8936812b42640859015049e0254356894708820dec877892a839714b42938528835f1eb435d8599035d036617983f701b24c2430f89ff0d520bac64c8f0282a3054436e40c9870a032203fc20d00fd041e2e28106835f172415641ab841a09ba0cfc5ff0461065e1e08fb881b3036419f40fb875e03ea0c9c1bd11bd019e0f5806682cb00a45ec40cf8516033a0a2c1bd0395003e18d800e82330c6c18b40d781ae0862051c31b0145007e0de801e822304944b5410d876e23f2077c1ed0f8903962df849480ef009435680dd07ae24042dc94af25ea426480a82630216043c0ca824f00ee07ec1098441012a025c0f090ef03ae34cc5bb8b73016a2df2025c0cd026500960358025019e002421a804b01ca2f145d28bc9040a122c46d40e5809600943aa806b01ca163c2eb850313e1039602581190049012e012875500d6175c02589d080d700940a2810d0b7201ac06780e501de10d43aa8bc9040a1eb40b68b9b07c6006c5d840ef8b7200245858b15162e2c441e48ed701de4ec2072c025028a16e403580cf00124ea442d885d1dca1e9c0b292510eaa15bc072930302222eac00d8b9681cb05140868025019e00245198a390792163c072416596162c4474984510872163c0ac90a8828b0094086846302331d5448b410d8232043401285b9019e1d5421a915b17921eb45cd4119821a16e419393a90ade227401280cf07a21d54333912b0dca3edc5b0410d819e01ac0128119162215e42dc8b1504ee217c3b6867113ed03962dc8451086a16a410293af0ade0432067c0cf0b8647ac012814501ca163c21a8755094a08120a2c0250096039208cc09b0b1e01ce27c843900e504462c78e4081cb039408880cf0b8600948f585b90b86108453984350eaa29d410287ad064e292400d8a6080ab015423e411181ca175c33e86710221039601283ed019e0f448d98755225645443338435245e4d8433e85b91baa392c072867125c62dac08c8b82821b056404e40efa1ea2172067c10d0b1e033c012806b0b721d5422885a90b7a0bb48f585df144621749d787a701dd04462828e2e821b00943aa8917019f0094067804b87da0f443aa804b22a244ac33384350e72418c8168f770e95033e012806b001219f41f683d10eaa4544895919f1c964d846ea867101ca2c1205ac5790b7e464c05a40a18ce6088c8bb8e748097026c2c79453087213e4025409d8b860d642ee407b8b7e0a0a025c4af125219e2019cc0f064e3002012c5b903260094076806b133600cc03d89050bbe50b41d083e310b621747a987a703d2012c5db8ba90966189c64087eb0a7a2eea025c009032601ec01985b9004a03b4482839500d6266c2ef885d0f4e07dc05081f502b202ec0f4883307ca0f8c04e8125037a07748de810d022230940ab8c810042311c04a856f03fe163c02540a19816033c5cf407b832601ec012806b126a3fb408f80ed0b720b6425f8033037a3b5c482885d072a1e9c0fa81590316028493d84390b1e1bcc37681e10a56090439585a923a102862dc80ed05b201f405085d70a0a0adc0a28bb5089219c471190f71c5d05168f68214814300240b24033832601ac4cd85b9004a03b40de8009165624545878145168e049421085df168a216c42e886110be210c3d387d3105e220c3b6944d02aa080c05d80cb017e05640ae80a1047e2c745a1818b169219c4224883b08f211ec2d081ef0066150a0abc19702ad01de04d8548804b01ac03b8025032602764cd85b90bbe21743d3809d23ba05ec6b58bb682ff0f7c2e185b90c4105ee004817e804b01ac2eb80770012064c2dc814502f628dc5cf8bb9004a123c76b80f507922e5442e8d75285a1e9c282817703ee07d405d81590b1e055c197809303c505ee035899b02f60f2c03581450b7212fc0de800923da294c45f92c91dae291c42e87a7289a07d405f80cb031608142b7818d1196207c0cf84630872163c2188e18833f47b42b78214832701dc4fc85b900d608042dc85651cde28920bdd1eb14d905165878b4723da287a042cb2f11b62cc203bc07b00ee06bc0a28085176e2e5420a8bb881634c8433884c308f214fc22588cf0e3902162e1842117d24b24622407b80ee06bc0a2807b172a16e43d68bb880f701ec03b81af028a15ac2b780850356312c964817a810b15e45f392c9187d01ee25f8077035e0514092807b0b8616e42ee885d0f4e00244ae8b9f172a23dc74983e50056477c74380f9058501ee0d785c30b72177442e87a700ee0514092800902aa51340ac80bb047e16e411c85c30b72177442e87a702aa056442f876d10b63b9425f81bd00f622542c2850d190214b437280850622475c61f408592e62f9c5ed8beb0ce2015a03dc5b90b86177442e87a7289a02fc0aa885f0eda2184441807b07ca0c449ff91df1386) (ReplayFast.packedGroup 6 0xce2db8013078251ba015c0270026083400f802b159206ac2af8afa8057004c013800d003e00ac0148ad10abe2b4a015c013003e009c0158ac503a62bd2015c3c100260f7c2db807a8027009c106801f001a004c0158a970b7e00cc3aa8019026100ce013802b003e2a241068a970b7e2a4c2db800d1516236400990b910b6217442f8f5304fa1e9c3b68e9311ee05740b180c10292199c54a86e509661aec390872509d61bf40b9402b8026012c8e44013804e0034106801f00262a4c54b8a8f151616fc0158a89026242e443388111056061c546402b804e007c2dc820d152e003401a8a8a8027004c08983f5004e083400f802b15ce01fc2df84211562002c03382f306a63c5a015c027041a007c0159455065a06aa015c02705e6044c1fa81eb041a00cc78b4013803e009c01880130a42004c013820d003e00ac564864b035500ae01383c1002616e42df8623003e2b142108aaa8027009c2dc800d003e01c40418ae711d601fc5608a9f0b7e0f2485c885b10ba218442f8097002609f43d387d311061db42b7839303ee07d49ff8fb70ce634f401580c102ba233c190826d00a61da2041c071004e16e4006820d003e175404b83f901d20e4c06a8077949a3aba038c0270b72007c038807f004e16fc2ef886111062b0457480738d760c32038c3c1004e16e4106801f04b2177c42e88670f4e20440fb81f5017605640388197159101c6013820d003e09642ef886710222174419885b006a01c45624035878200d2038c3d7041a09642ea81eb158e514425983a11002094c45e404b85ee009c42a403384fe002c0384031801e04cc5454027804a00c401382f32391009e0258025006209fc01385b907ae0fdc06c818700e601dc600803307c63a5c2e8858910a225ec55a890480ef012c2dc85c30062009401382f304fe1d1c03985df10c2220c42e88330fde1e9c42d87f7030e03641fb83d7079223dc74980bb02b23264158890101160884349830527b201dc1f191a3120a03b48c882e50d6209149ce86c680ef309c61291890b1e10b4295407393f2012e012803105e647240128031019a012c03980d9165501ce02580250062033413f82f30e8e0364a1d80848097012c18d80250062033413f82f3004e16e41eb8747168a061c4cd858f003242e442e87a7156616c49ec808a8033061c1fb83d704fe03ec39c87370116006435489651242029a025c0250062033413f82f30b721d1c0c3804b11c222ac310404b8062009401382f3019a061c2dc943b2752236c03b8b59167a2144286882b1e3a2aca018c0250aaa00c4014804b07ca170c013809b0b7201cc08c856f064e477c3048105015501ce01485b900e615ac2b7823907ca0f142018eb9100e05647728ed31f3a05dc60e81e519020e2a039c3e50b8616e48ef81050c123032025c0250aaa00c40148025009616e404a8029004a012c0dd811903a900c601285550062020c1f285c30792009c04d85b90b1e01cc4fc85df120a216c42e886101fe03e408287a70fde220c4e18c4516f63a4c9ff88cb04fa242479382090bf20b0418e87270ffd020e0128555004e00c418d809b0b7206f4092858f00e6020c4fc8beb17da3b5c640885d17b60e2c3d38e971d2605dc0ac860281070f242dc856f275202747fd885d10c2217c5f5897316d22fa43d387d30eda06343398fb711ee075c1908270806300942aa803080ef15ac2c483650bb100c62dc8031010601dc04acb470d7626c476b407780ee00c4041831b0b720f74a288809101e1e9c41f8e9302b2009c2dc815f1dae0e2c6408b58810716e458e8643164501de2dc8031275221844338883102210145a38083163900c618d802721324bd4085810f006100d61ee807a8063084c1c5815e804f00c401380350b86009413f82f30b720f5c0c380d90e8e0acc2ef885d10ce1e9c40891c90b7222646048c231d260c9c0ac81d9188100d601280cd0b722d3c76b886710220334179818716723b448e48b42804f00942aa8027006216e401a8029012a00a42dc807702321eb46094077878a16e42b78ffa806b009c01885b9024a00d403b80958f5a30fa03bc17f004d00d61e485c30b7225e45f383df1226202440789b928923bac3d3883f1d263b5c01a4027804a1554018802500ee012c0148b2d16860f740e3802680ef00c4051809517ce2d0c84c807701da30fc4ed8c3c812b0f242dc8efd00f60254a578bf30392315a051d2f51686025658f81c9169d00c6012803105e64724018802501b20094018827f05e6175c0c3874709fe19c433e838b1d5d00c6012855500620c6c01380a30af216e404a83270f5a493c055c94b184d0256012831b009615b4433881103062d1c4d9856c81071aec4d440318af200c4041924f0ce216e42bc85c30bba217c3b680ab0f5a0f946138e87064e05dc62580950e4502ae2dc85c30bba217c3b6885b1dca2f6c1938e970e4622540bb80958df617448064083806200941eb80950af216e4041885f10ce1db44088405166e19c405a872516921b9428685851e52072a041c5790bc100c62dc80fd020608e409285b90af2170c2ee885d0f4e3a4c47b802b10be1db44308883105e216c77280cf01061eb41f289c323be3a1c64080ab01fe00c444a88cb0f02034413e80b0810716e42bc85c30bba21743d38e9302ba)) (q (ReplayFast.packedGroup 6 0x14c01385d503d600ac00c8ae915d617042dc8f7d0bbe12ec42e885f04361e9c3b68e9302b248347ac898d15ca1b942b591d68003014c000901502ee15ec2dc80868003014c18d802b000208bc0128405101e20fc8ac807d24060e3499f400180a600ac02a80570002009410b8ab0800308448ac885f0eda3ca437686e50ade0f5ca2988b504223ca437286ad0ade456442f876d1f6e21843c4885d0f4e216c77a802b0e421c9437d87050e0219c493986b100d64c54000406b95822f9c2dc8e9311ee163c21c815901760782000c8ad02520b2c0908fcb0001015e02a802b141a0094051821080ab014c02a802b015601f48ac885d0f4e02e442f876d10c21e242df856f014e0f5c2ea81eb0636175c050806b0116140c03880b100ae4f6438285b50e421b9439d8eed0c2102c601580ab00fa175484c819b02ae03b408b84d1044a4c5c456812900f233e42c781da8143456442e87a7005601c42df856f014e0a2c11940719ad63112035c3c92851015e6b58c2480ab00ac055807d00a616e49d4885d10c2217c3d388830eda00ac53585b911ee030474980ab00fa00ac53684b3117e15bc84c80ed145620ec0a7844f1195014e02985f700a600ac4cd904480a701c4013805302fe16e43218a9480a701c40058027024a00ac54788eb01422ac41e3806b15d617442dc850d15d24b2476b8ac110ba218442f83f70f4e20bc441876d1d2607dc0ac816302ba02fc9d883ad15ca15ac338805300ae015456c842d1f42261c297872d026d01ae0158071004e02845588a8f078e16e42b78ff310ba1e9c0fb80bf10be1db44308883013a00ac01388eb15d20634465806b153d02860138a8f00160f5c06e86ad12022ba40d78ac080e300ac0508071015608a2038c0a1005601c40588425004a16e44fc8e6f150d02c60158229014101c62dc945500fa084428680251406170c48983df101218243d3856b00e2283a050c02b014202ac03e80b122b221743d380b9015601f42b785d70a0638b42c780b4817335ac57340b58b72456442e87a7079207dc6b58cf928ae3112058c02b014202ac03e856f143e22fc2dc8a6b07923fcc536809d10ba218442f818d0f4e220c3b681f714560304465814e815708342128024814300ac0508425004a2ac454781911419029e01291f1156102862dc80a1005601f4051856f0bae4ea442d885d1dca1e9c05383250792477474981f71562056405d83d70d5a04dc9fd945324c616ac17c40a78bae00943568f2907923a4c0fb8159017609249fd81e1099a38b2051c56f005628340128ff31e52217c372876d1f6e28aa050c02b014210940128ab1151e283456085c311b902862dc811f005601f42b785d72752216c77280a1129a35dc08885050b1e2a3c1448ac08143246450f40338b7e03d40b680e50966189c1d0853d0fd500ae019919d0055026e2bd91750ce61a6c9b487250daa1baa035cfb70ce629ba019c033270a00aa019c0090065018e18a87cc80a719cc0b840338bae1d54949875500561dc400d802513d100ae1e88755005604cc0148033004e002c00784510ee21ce42e8869300c601ac5998053174901ae2b881b300d5018e5568ad325922a2a019c03300c501ae1338b3080c71d542eb802b026601ac949403383261d543b882fc805700ac22885bd208900ae2e58063001611442e887550ee2009c0158ab9152e028c564402b80c6009c3aa83d10e721a4c0158a89152a15bc133402b804e16e401587ad1dae217c2b7876d006500ae005875507a21ce435386a10ee2009c18d8ab7005615d41bf8655282a028455240638b7201ac04d806304220092031c20d00c608142478ac8813701ac2df85b90eaa175c04d85030bbe216c7728cc71d9a02ac05386710ade19cc764858f160902ae2b786710ce63b242c78b6a814f39c43d68a2c80d71d543b8806b0135028e9648afa81370ca423f4095821a1162042c5b7241227547de40839aaa0f3c6c7407f83ca1374295407b9db223da039c3e307924b92038c30b1d25018e1068a9680a74b2460e404b830a021a01ac6ad21a900662b7800b0b9614cc01385d728aa2ba42dc8ff310ba218442f87a711061db447b8e930176056401a8ac100322b6405a870515ca1c8427c8439052d00660898f170172006201ac0270b9601ca00cc3b90ca609740d2844103f6078427c85928027037435683d71201002e013800d00161d5400985c3041a007c01a81ab08422ae400c8afb0abe2b2201ac035004e003400585b90eaa004c00f93a910b6217477287a724a2051c56e80190056157c55f4035804e004c2e1820d003e00d40d584211572061c18f8ac8806b009c2dc8013003e012c01a8ac50f5a2bd2025c01f004e002c2dc93a910be1db442e87a7030e06dc2b78a3e806b007c01385b927522184441885d0f4e00340098035036e28545558aad082a0b2447b4035804e004c00582f70b724ea442f876d0ade1d5400f8033082a2a942eb86731d3e3a8c20b8ea4806728fc54e402b864e2b7a005c027003e002c57380130b8607e403f90b910b63b94192802b1582061c55885b70ade018c54f402b804e007c0058ae70026157c574400b8056004c1ef8027001a170c106801f00662b4456a85b721721644482885b155a03b4772800b24a22b32019c027041a007c019945515ed) (q (ReplayFast.packedGroup 6 0xbdc01c802d037613ec0ed82f3038a00f429185251b96053492c8393284a02a201ec391029900b601c81bb09f6037417982f7005a02cc2fa90110be6138c2d6829d05520d740e2816b007a126473940b385e600e40dd80dd09f600b40a186a50166076c2f381dd87e6218a0a1c88f1db6050a0edc4fb1fd502ce01c81bb09f603742ff85fb0d5602ca0ecc3a9265d07165528a85153a21dc54f41c18b160e4c0dd8525088a183c2c0809e837f0f4c29192330a4a3dec9514091812207040df81c51b61070668f81c11a1d075e801909706c506c62c680028013002402e415386d21c62077c3bb02a5012602491b080d317348418f71130e181438680ef24e606c403441d587460e5c15a41d380061d4c8a2909907f2173c0f590070e9e49f42f888ed0d0a1b6a0e7c5cf0bdd072e01481cb05ea0bc407d80cb03ae07540e7810b0446074c2068e6a839f075c0e741d383a6075e207840b27ce0bd4207803101960fa43398e4b0cae18bc72841d585e20754207840b245e1cda0eac2f1039e44ec8d783d10e75074e1f491ba839f0fa41e691ba8397000c01481888277024c09d40d796d613f406b40c7991631940df8c8e80f7031c2dd807a835706ac200418f81563e7400540d181a2063c06a41c99c7614dc71341c7820e47dc7e641c38b9a17ca000c00125d106ee00084a8836f000422e41b3800251ea0d7c0011fc906ae00092b6834f000495541a5800221c20cbc0011531064e00089668323000455d418d8002299a0c4c001149d061e0008b9c830b0004593418380022b2a0bfc00114e105f60008c5e82f700044f24173800229f20b8c00117c905b60008c0682bf000461a415b800230c20aac0011855053e0008b5c8293000463041478002313a0a2c00116a104de0008b56826700045a0413180022cd2097c001169504660008a28822f0004576411380023122088c0011885043e0008ba6821b000460d410b80022972081c00115ad04060008c1081ff000457140fd80022bca07dc001148103e60008bb281d3000458c40e780022f2a072c001178d038e0008bbc81b300045b840d780022db206ac001160d03460008b74819f00045bf40cd80022e22065c001146103260008b86818700044f940c1800230e205fc001171902f60008a808173000450b40b580022fe2058c00117f902ae0008bee814f000457e40a380022d6a050c001183d02760008c588137000462a4095800229da044c00117e902160008bc080e30f2c857406b9a4e22147204061815e04bc9c9405b8e1a4d1a02ac3f7223101460008e071a2e36b40f381c30951000e0008002809b4054022c7051e4100ee0009185000500e60008e5f000500ce2e4873080630004167402b80024c8c9858bfc80530004a564027800230ac7bf8b4a804b000401c401f88c6022200cc00101ea03cc5fe401387ba492c981400f8b8a1aec07b874112061b341658f270d9e4cd427993ff0c3a1a7c030887904a1003600082cf14e1002e0008c4c80130424856400180020024006800b004e08ba005c001001e002413f83d307ee002c0f592a71906003498480130056009c21280190d5a0d3c4a98241043e0254939401980120034013821122b2218442f88830eda006400f8009001a009c108856f0e0a461c5bc8b7b018e3bdc042401f945615bc140401996e63bdc8ba400b800200249a080010012003401585d7004e003c1fb930900260844212827f07a6456442d885d1dca3d4c281887319524a7c00c85b9001500666548b45143e2cdc38280c7005e355c39e80e30129004e1e98385008a032418790b127122882005d25114be30940198c268003004c00580270002159400c40138016007c0128001002600648f685f71559004e0128012803f08bc00540198bee2b4a009c0010bee282a005c0010056002c595800f199e00040158a53002630342e085b902f6177c1088f2910be15bc37287ae802700040158a5300162cac2ea81eb001e175c00f80ab18162b3c60785b7004a16fc2ef83d710ba303428180c7106615bc0269209098e0564349842d03e6142439d852b0b6a1bcc84c80e70b1e23b408b8c091ee6069c939400b8b8600ac000800f0032009c0058acf002630345cf946110b6217477287a70b7251340aa80cb017e056c014817d020207f2014c02b0002009c567946110be1db4430888313121d9c445809b16dd00662e180010056294c00c85b923d62e7c108805b18190066000802b14a626245678025042245642b7885d0b721e9c606816d031a03941ca8189013a07dc06180bd0eb622e2007c001003200ec013800f0bee00c2007c0190bee00ec013800f000200a400c81d315a500ee00c85f7000200ec01880190052073c012403b800200a400c803b0b8600240128aad1d06282a01dc0010052006421285c307ba00ac01d4019800200a4099802b0032009c0078b2b159e15ec1888c0c803300040148133005600640a28b2b08c2294a00cc055000200a4099802b003200c450f80cf04662d1a00cc0550b72000401480510b7200ac00c4055800200ac08c8211004a2b3a029c0d7015e502200cca470f5a29b2000c053000200642fb800b004e1014407883f0bc215ac02a80578baa07ac2868f7d04b612e425d835b043649cc82794650cbe042202ac2590c0100661d380010016) (ReplayFast.packedGroup 6 0xf1420088090f4e143418d91bd0812457c24b80fb0176056405c83d70b0a14b4295872b124d02461ef83c50121020e3aa8073023205fc1ef83c50106025e0c48091a49a02f2041c75502fe01cc08c83df078a1004405876d101a220c4038ee50122020c102924101960c0c33983d70fbd02463aa8073023205fc1ef83c50802202c3b688071dca020c10294472482499c05c80ed019619cc6fa8deb147a19f42c78df30e2e00bc1b3873d05d1020e4c387110ba2016c64086bf001202e4084849708ca05cc05d86a72746261203fc1890396453a039c07f01f602441f8808300e6175402380cb0a0601de339807680e7172c0bf818907ba01fc07d809107e20f141fe88071ea6175484c80ed2406081405e85c5120605cc356807280ff172c041828b267d01be0f585850f9e153c286949300de02dc109807e8123172c0bf818d07b6020c80a8177012202e476888071012202c3fb87ef0f3a4cfc04b810b1df6216438b867a812f4d0497c40918106172c0c694af040a1c1480a817702fe0f6c04b88070fee462c1ab810b060a4062041c5cb01220e441c580cb031a025c40394af040a1c1484c80ed202a07440bb83f90baa31ec99281eb108632d40c482db017a0ccc0838095087a24cc29887c1066e020a04bc17f1da20632048d2f501960fc42e581eb07260c3c2ea932b210231c43398df481071bc4163407380a64a5a035c3c9078a0402034c0d5264602fa00cc019030a03dc0514063825e044c039800a80c320ac4f388cc80bf002c07b80aa80b309fc9f94051878203140d0404982c203146c690871aa5011e1eb86ad1e52498c01e402d822a09fc03383d70d5a018c06f82b91e5a08dc16e86a503b9007602492f50092000c01a80e3001a1754023806707ea055400e9015213247d442b8115028e1c14028842702ce016428180cf005a1bfc030897e80a35084889822d1d6100762ea804907ea31ec001803501c6019c80a909910ae04541c5842700b2033c0168503149a0072024c00302fe00d400680470092140c028802511f50146001803501c6003402380490a06019c027d01506be3812024c5d501c6019c1eb81a5084e3ca4931803d2225011e2ea83f5006a038c9e1806680870f6c41583072892201c2cd87fe80830f14a4f8fb8807b514c37684d8806b00d408b800302fe40540bb803d240601f42bb83cb018a0094a388100807b00d400190152132045c0bf80c5004a04041c68161010500d6001817f051600340de94af2132405497a807d01da05dc0ca8155018a00d4055833b00160ccc01e86b127b61b0435f873d0e0a071c7468d611d3a3a649b1804100864a442278d3705ae399474a8101044608ac66d403da95e00d40559015213204540ca92f507f217549b99273007a4a94109838b000604ec08885051e7e193a01ed2730df600f4440889707aa2084067403da4e6000c0bf80c5079606542ea83f905161f5c952802d06060b9c13980cf18d20a4411088c726c634a201ac03525ea05541f08275000605fca57807d018a0f2c80a8177213203b416687e10fae4664349932b0e0a1fec08040358d76002a016c375111e1d4200ecdcb1a76506c6974017803a351c23b846d1d81001e00191cd006a0bdc1798039005a001c00b86b1027e13ec27e867d007a011c495857d065617ac8018362808f01a45c0403d8b9a011c01e90791ff900f62e6804705360a8c01e8c9d0092013c1f983730ea1013e2e6805f0bd6014201ec39324a600f419c80c6808f344468582a705360e4c1c8803d046a1a440ee4035812e473200bc5cd000e0bcc01a8ca11c3a385c828813f027213ec27e80971f5e34646b88e1b008e005c23b892b1c32206484b854b242a20a200bc069002d011e650826b04d23724700806b1bb500d68e682f3006a181c8288125027e04f409c84fb09fa025c7d78047009e02443398b80812300d427d84fd012e0bcc8288607027e3ebc092813d0272011c027867300d101ae14d82a306ba45f2034c0d717061054582404f88ea24c42388c65212e197c68f91030d160172023cfaf1a4235646bc804f08e624c40238e3a809f3ebc690804f0516005c2618e43054e324c0d48d1124ad011e2c09096806b0bcc0928e33027e04f409c84fb09fa025c6918d5b1af600d423a867d1c8900d6027828b002e130c72682a71ba2495c132826b1bca2284722401797e231440828b4c800f4734003803905ee04f427d84fd002e17ac01a8581013e06fc4a14035802e179427e84fb0a4617ac09e813f000e00b401c82f70a4a3dec28b8035055218e40e0834706920c3c1c84035841e03bc8648392802f13ec27e8f7b027a04fc0168039006a024402391350a3e11142fe806b0bd203bc15c83af07a616d40ba8017097900d627d84fd1ef604f409f8007005a00e4179803511361114319863d00d217c48a085a9036a14b4779853507a6054c1a14069888a18f4828889b1ef617a403480a91dde06d2054c1b903b23c02034c51f1ff203bc8644035800a011c04f900903720da40348c7c800f00e40f585cf239a04f409c84fb09fa224c1058f7b03b20fc444d80071a0e1434308402d807206ec27d802d054e037427185b305360bdc01e8039037613ec702402d807206ec27d802d006900f61c880a9072500b60e98039037600b481c81da805b)))) (q (q (ReplayFast.packedGroup 6 0x1cc3d381850262065c8aa80a300321fa2009c00300e60004200880d1106201c7a98ef5069a0efc0098185001e028a009d2ed0026060a00fc0f7105620344418789100e3d4c77a83db266a1aec16585e3025604a436680950496093430e80230166007c3bc877f1ef2233c7d8893a8023480ca5783f903d6172c03f838d1bd600441b78f3b05fe0f5c4b840118b96480ca579099202a00441c68deb05ba49cc7348067060502d619984cb044902a633988f2813f203444188071ea63bd4007409b82b201c2045c0c50f1502264d380511011021e01c8112810303b484c806880ef015c755406f826249440b6404f9c5e02f470b404d809a013a013c0270201013e68c8d21013e346a026c04d1c3602a4713404d816602f470a403980720fec0438073080a201c4068ef51ea6220c026834d07e6140c0be8033026e175484c920301da01f49608079009e015405a8005044a03345269437010101561ee800e809f0fec0438073080a01340be8033026e480c03e81eb0a06203444188070fee3d4c77a83d70376013c044808b0169013604183fb080a201c3fb810d02be0f6c1838077009a06ec8a4805502910136041810d02be021c1fd8405100e1fdc037804d00f901be0419099033a0e2c0374077810e01cc20288071dca032202ac0870ba20fe42818083019a0e4c03b403981be2c4c1fc805501ca00e4202880b0eda1e74403884307f61d4c04d80eb20362e8437d940d02c216542cb914100fa15dc1c087230a8207340bb80b31e2e162c9ed8ea281bf00e406f8a3a80ab00e451d80551626037e0198bc280ab06ec1fd803901ca101440387f707f24574a579015175a01f40bb918b01362e8201cc03903760f1402a80df101a220c1e280e501c22c4c0e78bc3011e178a070c3dd249a2f0a02ac0e51732074c58992ed178a16043a982a500a9037e44c81d3162503760708002811b16642ca93ea80eb023c36840558ea601d402a8241011a1b6439940d7839236ca065c405100e202477287a7265a032609b932302f9031e0018072805b000c016401b88f2006a05ec47500350206040801a817315cc00d40b388de006a054c4690035027e233801a813b3ab4041405b8ba2016a04dc33d0105025e1e48208812b13cc2ce84ee800f0bec0038300812300c403940878006021c048803b0bd6128c27e801b0ce2392a048c003230a000c04384fb000e0f5c2f585e50e721cdc3518c99229a26fc25e80b70281023e338801a810f473400140858dda49aa041c00300fd015e224801a809300a4024404b804a0284012927f01ea1edc3c4804a80930094080806b014201242018807101a3b943c4932302624264076804b91a20362024c02502020f6c1ee83df02da059409890990baa03b4648810d008e1e2c062810e8023333c03f4005802200140cc84d0802f12b400b801a805b00a4039401b805a015c00d8c3d0b7604443a98fa9181201242b5858d0b022b94620804b0852021c0478b4302ee04d478b8bb5012203b44374049805a015c8c28110803700b402b8111230a00b402b81110b0231042c68ae50ea63ea46048c3f0ee22ed42e685f314d2046c024808f00360bfa02bc0e10eaa020a016c02d0ea6173404281d300ae02542f98bf1169a21dc6284095810a074c02b80950cb62c445cb8877177d025604280070eea00b2044c3dd0d76003c07b81d522910216016875301120f5c39b86e5026a023c042856b07f6227c382858100f90226016875300ae0fec9414085a30a00b202bc02d07ee17343a9874f0e9a1ac432e848c805b000c04a802d018a0274198878b262a0512016c085000606dc1e08095005a027c0448097028a4bac7dc809b100e1ab47948f5300ae16642ca93ed0139015e00181b7012a0f047dc88090f4e201c7a985d503d60fec4ab943301fa02ec8ed82491f16015c258809d00fa17149f64097810a00b404f8089000602540db83c1012e4cca04fc3d7000606dc1e0809507f60ff497588071016026c772876d0d5a3ca493186e50212514c37686c112b603240d9807d22ca28f437d924124e60512016c085000602541ed83dd07be023c04481450baa4264076802d1922026a04bc5c9013902460e98a68811f056c3a9808f03a62ce40ad8c2f0b9a17cc616841517ba18b41eb8a071755023e0478c2301c2056a047c15b0ea602445d58771185a023c45e8b38812329840ad8097018a3ea460189a3080a2b6c403905d1dca024459c40978ea6056a048d323185d023e0478a07185d023e0ad8bab185e10543208bdc810700c4001809480ff0094039c073086a023a039c08300e63ea40854073840a01cc08c808f01060f447bf818d225601fc1b680b8811f020c039811902fe023c10282af031a0fcc065867302f2392a047c17f078a01cc08c83df010610044038ee5017a3e840c683c50b923e740478189017233441fb86bf154210ca041c07302321d540bf83df078a025c041875500e60464085817f07be0f1420088090f4e024403e85d100b608f40b991bd01f61bdc99586a3033e243a048c10b07be0f1420088071dca511c92880b912960632041c75500e604640bf83df078a100440487ef0f4e020c0c682af060e01f40488189013e05cc054835103ea07c419186e50b363ca43b2828d01f502a60ac8161075a161405c409f82fe) (ReplayFast.packedGroup 6 0x7c08780c500e204b40ac807924f612ac3798c68803f020c1eb882101b100660098533016a04941fc85d50032163c992850500ed00660098533016a049404183fb0062101440387f71ea620241fc806b007607ac002800d00320084794801f0e0a018200fc0c5030e007c38287a280430c1c3f780830dca1cac3969113077a09cc1a880430eca056405d93fb03c2133421c805719e90066202880d1106201c7a98ef5002607e402a803c801b065411340058a6602d42e283f90baa07ac0028019001a1cac37686f324c6090402e8d690cca1f0401a80210a224c4c2da93af08b212c402b87608043054401085af0a3a00da006c01901063ca4006401982d205bc19d400d8a6602d493d85310a0a015c121800d1b95004e1fd80228003006401d8001005200940de8013111900660148022800300a40128019037a0494003800101a6405200cc02d037a004604181250046480c0088018804704940034019871a4be2003c073004a001c00c80cb0202018c0aa401980e6009403580070122008c1df80270356201c4058ee50fee1db403780330266462c00c870502ee06bc1fb802f00561cfc2c78439010a1c4c3e0866301ae19cc0684023800e01cc012801900b6062c1c68c9d277a244401f93a2803301cc012811f0032008c6b740338066009403781270181010609b803b02bd00f60c281710077172c0034035822a4aea011c0070715005e8338016803f049403f810f01c6064c0de800701f2007c073401b806a038a00ac0b7015e1392006cda306423b0a001c01500061d4c00681bd01ba250a00ac6f70139003600187530006070c01d81b1037500260278d1c800f031c00480070196001c004909901da32443c580c5010d00260038001000601cc2028807101a3b947a988830012261c35886cf036600342c481a3088e19cc040809480130024001800700e61014405876d10121e9c1e2807d008200cc00d80150046175402340239e521b9435680d51f6e15ac02384390045005600d8007000601cc000807d008200cc20288090f4e0024406878900620fcc02480e9018a01c4096815900f2163c9d7927b002a16a42d8872d1f9200f2024d2f50001006e003800300fa0104202880b0eda2034441882f07e6141402b808f005601d405c86cf0df61a4c00d86b1085a15443a84041800e000c03f840500120af4405876d101a220c06180a1001a023c015807501721b3c32486fd0e4a1a04374823a801b000c003800100e6101440487a7001200c41e284390b1e0034931800f0e5a00f4011c5a91cba25f2007cf290a62026c073400d8006001c0398405101a220c018869311861cac368866b0e310026001800100e600247948c8100fa1b94003834d001e0f74006400f8002000c03980091e52320437286ad000e1014405876d101a220c058803300a6061484c80b511e60474335808f00ca003a006c40510161db44068883100e3b94981800d014602a405f400f8872077a006c09f08090026001800700e6101440688830f1220243f788071ea63bd403f834d001200341ee80f7011a04ac02081210d764cd436786cd0c3a3fc416582cd0326043c323827b053e025a006c007000601cc03f80090066101440687891012061c0b28073000e03140288129262a0612004c0b101ce022405040078012003400e8006801b002c0048003001a01fc0808073025e03d403d8113001e1e146fb80bb018a038c0d293fb0b56011c003400f80060004039812f00fe040400580f500f6044c0078c81028e1724004800d00d63b947a9818f03fa008c0238302804716ac39f802f0a7e0c0c27686ad0b321f0c9fd400f8016003403987a50f563b943c4818f1bee02ec06280e3034a0f5c794926327f616ac01e4009800601fc080800102ae0034039800b0012175484c801d006a066c0768d4f0156038c03d86bb02260694794805300420194036800f06fa1cf4745400f87e644140678a4d1a510026039800b020204bc07a8d6d1be2047c49a8503019e19cc6fa93b9282601640714001800601cc00080090baa426480a9203003a03b40bb807d080a202c3ce80230376011c04581908013000c039808300d60004004800f0262065c024814f130e016c35f940d134616ec062813702123ca4074404982c215dc202880710163b943ce928900d1003e0398899100e3b94991800f00fa511c053402b811e02e4391400f9132201c772932310121e9c1ef92eb130e016c05380a102fa1afc0b0807102123ca40734009822e04bc080800f028e261c02d800b0d621afc4548113001603d42e489870d6200c400487b30f6e1e9c3b78ee322a9002600585c90ba2261c38881fd02ee1434004899d131e514c7b48098801f15dc0c0867b0f323b9488e800a8003020c000800300e64264076800f006a040403d811307e6000c79d8073006217540d2814a801f000c039803124060efc1a68405100e20344058ef51ea6220c3ce802b03060f7400780a68057000c0398031077e40540bb802387020122009c16100910006041806b0002045c055812f0202058400183e500e603cc03d90950226051c4c386b1031e1ecc3db87a70fde1f9403882cd01c60e8c22f4001810601ac0008401100e202477287a7000601cc0188013130e1ac4011927f014e000c039804b22aa165401540238006)) (q (ReplayFast.packedGroup 4 0x75c0004013a0c20002008d1850001003e2f28000801b1604000400b8b1a0002003c58b000100162f58001818e00a40028125000202ac00e80068003049400383f9000a002c01d800500360f5c0aa83e1001e0c1c0f582bd0636000408b806b024a03dc35d800d00221b34349873b22264a7c13982cd22361f9c2d2859f228d004635d80f70076001400081170022163c0aa83e1001e006c0f5831b00d621fc4408ef51ea61e9c166808d03ea09cc66f8159253e50740894011824a00142ea82bd0002045c33e808f0016017c28286bb1b0a3abc7658c7b264a005a007c005006200943aa8100800b0004041800502060f041fd8125002600ec07f937f100e1fdc0188011202a01141df400581060fec035840510121e9c66f880d0f121f5c00981f9000a043401c817b008205f40628071052a010c094806102c60574056827901e21a0a002c125010600c420288071ea6004c1fc85d50076003c00c83db034e05b409183bf035a0012007c125010600c4202880b0eda20243d388070fee004c01d80a10182048c1df80b50e0a462c01581770872163c78b800f01b61b9439593130e3e00540499496803304941fd80130032048c03e401981061014405876d101a220c3c488090f4e004c1fc85d5007614cc05a801902da1c14015858f0872) (q (ReplayFast.packedGroup 1 0x2c00380a5009a00240028000801f001c047800f000e19f40028e2e801f004c003800f002e360c33e808f1961005e00180070a010056003867c8003) (ReplayFast.packedGroup 0 0x2200540068003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33948 : (runProg 6 (evenMask 217) (s33948,get4 s33948 0) p33948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h40 h56 h60 h64 h80 h84 h103 h106 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4676,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5587,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z160,Z3827,Z160,Z160⟩,⟨(R u93 Z1076 93),(R Z4878 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,(R (R Z6110 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2682 49),(R Z7584 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,Z4101,Z318,Z318⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5195 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6630,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u60 Z3007 60)⟩,⟨⟨Z519,Z4401,Z519,Z519⟩,⟨Z1412,(R Z5373 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2269 106),(R (R Z7117 u24 24) u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z4774,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3866,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1131,(R Z4942 u84 84),Z1131,Z1131⟩,⟨Z1863,(R (R Z6310 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u126 Z2768 126),(R Z7667 u24 24),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z351 u103 103),Z4218,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1327,Z5226,Z1327,Z1327⟩,⟨(R u106 Z2172 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z547,Z4469,Z547,Z547⟩,⟨(R u29 Z1476 29),Z5434,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),(R (R Z7247 u28 28) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),Z4808,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z1756 106),Z5711,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2558 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4006,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1164,Z4968,Z1164,Z1164⟩,⟨Z1930,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1930,Z1930⟩,⟨(R u127 Z2831 127),(R Z7770 u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4270 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1354,Z5253,Z1354,Z1354⟩,⟨Z2210,(R (R Z6838 u28 28) u64 64),Z2210,Z2210⟩,(R u127 Z3244 127)⟩,⟨⟨Z569,Z4520,Z569,Z569⟩,⟨(R u29 Z1501 29),Z5468,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),(R Z7394 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z4839,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),Z5802,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),(R Z7505 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4058 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1190,Z4996,Z1190,Z1190⟩,⟨(R Z1972 u110 110),Z6534,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u14 Z471 14),Z4328,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1390,(R Z5315 u84 84),Z1390,Z1390⟩,⟨Z2237,(R Z6980 u24 24),Z2237,Z2237⟩,Z3320⟩,⟨⟨(R Z612 u80 80),Z4572,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5524 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7416 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z4737,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1641,Z5598,Z1641,Z1641⟩,⟨(R u113 Z2513 113),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z3847,Z165,Z165⟩,⟨Z1091,Z4923,Z1091,Z1091⟩,⟨Z1850,Z6154,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R Z7637 u24 24) u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z323,(R Z4190 u84 84),Z323,Z323⟩,⟨(R u29 Z1260 29),Z5208,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z6666,Z2083,Z2083⟩,(R u127 Z3037 127)⟩,⟨⟨Z525,Z4425,Z525,Z525⟩,⟨Z1451,(R Z5385 u84 84),Z1451,Z1451⟩,⟨Z2277,(R Z7169 u64 64),Z2277,Z2277⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z898,Z4779,Z898,Z898⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5657,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3974,Z194,Z194⟩,⟨Z1136,(R Z4947 u84 84),Z1136,Z1136⟩,⟨Z1867,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1867,Z1867⟩,⟨(R u126 Z2778 126),(R Z7691 u28 28),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4224 u103 103),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1333 u28 28),Z5235,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6794 u24 24),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z555,(R Z4482 u103 103),Z555,Z555⟩,⟨(R u93 Z1484 93),Z5443,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,Z4816,Z945,Z945⟩,⟨Z1770,Z5720,Z1770,Z1770⟩,⟨(R u49 Z2586 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z263,Z4014,Z263,Z263⟩,⟨(R Z1170 u24 24),Z4973,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1948 u40 40),Z6378,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7802 u40 40) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4278 u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1358,Z5262,Z1358,Z1358⟩,⟨Z2215,(R Z6857 u40 40),Z2215,Z2215⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4524 u103 103),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5482 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2397 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z4849,Z999,Z999⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨Z2626,(R Z7516 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),Z4075,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1197,(R Z5004 u103 103),Z1197,Z1197⟩,⟨Z1996,Z6543,Z1996,Z1996⟩,(R u60 Z2961 60)⟩,⟨⟨(R u106 Z489 106),Z4350,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1396,(R Z5329 u84 84),Z1396,Z1396⟩,⟨Z2241,(R (R Z7053 u16 16) u80 80),Z2241,Z2241⟩,Z3327⟩,⟨⟨(R Z617 u80 80),Z4603,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),Z5533,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2469,Z2469⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,Z4742,Z776,Z776⟩,⟨(R Z1653 u80 80),Z5603,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3855,Z174,Z174⟩,⟨(R Z1116 u24 24),Z4927,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1855,Z6238,Z1855,Z1855⟩,⟨(R Z2731 u125 125),(R Z7643 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z332,Z4207,Z332,Z332⟩,⟨(R u93 Z1286 93),Z5212,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u127 Z3044 127)⟩,⟨⟨Z533,Z4432,Z533,Z533⟩,⟨(R (R Z1464 u84 84) u124 124),Z5418,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2286,(R (R Z7195 u16 16) u80 80),Z2286,Z2286⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R Z4794 u84 84),Z908,Z908⟩,⟨(R Z1734 u42 42),Z5667,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2550 113),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3986 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,Z4955,Z1142,Z1142⟩,⟨Z1871,(R (R Z6326 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2787,(R (R Z7710 u28 28) u40 40),Z2787,Z2787⟩⟩,⟨⟨Z382,Z4234,Z382,Z382⟩,⟨Z1342,(R Z5239 u103 103),Z1342,Z1342⟩,⟨(R (R u106 Z2188 106) u110 110),Z6811,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u126 Z3202 126)⟩,⟨⟨Z559,Z4494,Z559,Z559⟩,⟨(R u93 Z1489 93),Z5448,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,Z4826,Z960,Z960⟩,⟨Z1788,(R Z5753 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z4028,Z270,Z270⟩,⟨Z1175,Z4982,Z1175,Z1175⟩,⟨Z1954,(R Z6398 u64 64),Z1954,Z1954⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4294 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,⟨Z2222,(R (R Z6933 u16 16) u80 80),Z2222,Z2222⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z594,Z4534,Z594,Z594⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5510,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7407 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1015 u24 24) u28 28),Z4854,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1832,(R Z5998 u40 40),Z1832,Z1832⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7546,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z307,Z4083,Z307,Z307⟩,⟨Z1229,Z5015,Z1229,Z1229⟩,⟨(R Z2001 u40 40),Z6563,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u106 Z501 106),Z4374,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1403,(R Z5347 u84 84),Z1403,Z1403⟩,⟨Z2249,(R (R Z7072 u16 16) u80 80),Z2249,Z2249⟩,Z3337⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4628 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5542,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4769,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1657 u80 80),Z5619,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2521 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3860,Z182,Z182⟩,⟨(R Z1121 u24 24),Z4932,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1859,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1859,Z1859⟩,⟨(R u56 Z2746 56),(R Z7658 u24 24),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z347,Z4211,Z347,Z347⟩,⟨Z1304,Z5217,Z1304,Z1304⟩,⟨(R u106 Z2165 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u60 Z3060 60)⟩,⟨⟨Z543,Z4449,Z543,Z543⟩,⟨(R u29 Z1470 29),Z5422,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z7216 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z4803,Z929,Z929⟩,⟨(R u106 Z1749 106),(R Z5682 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3998,Z244,Z244⟩,⟨Z1146,Z4960,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z6338 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2794 56),(R (R Z7729 u28 28) u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z389,(R Z4258 u84 84),Z389,Z389⟩,⟨Z1347,Z5248,Z1347,Z1347⟩,⟨Z2199,(R Z6829 u28 28),Z2199,Z2199⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z563,Z4515,Z563,Z563⟩,⟨(R u93 Z1494 93),(R Z5456 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7311,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z982,(R Z4830 u103 103),Z982,Z982⟩,⟨(R Z1812 u103 103),(R Z5763 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z4053,Z285,Z285⟩,⟨Z1181,Z4991,Z1181,Z1181⟩,⟨Z1963,(R Z6446 u64 64),Z1963,Z1963⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,Z4320,Z459,Z459⟩,⟨(R Z1384 u28 28),(R Z5286 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2230,(R (R Z6940 u16 16) u80 80),Z2230,Z2230⟩,(R u126 Z3306 126)⟩,⟨⟨Z605,(R Z4560 u103 103),Z605,Z605⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z7412 u16 16) u28 28) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R u29 Z1051 29),(R Z4868 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1839 u40 40),Z6018,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7571 u24 24),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z314,(R Z4091 u103 103),Z314,Z314⟩,⟨(R Z1248 u84 84),Z5024,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2069,Z6578,Z2069,Z2069⟩,(R u106 Z2992 106)⟩,⟨⟨Z513,Z4381,Z513,Z513⟩,⟨Z1408,(R Z5364 u84 84),Z1408,Z1408⟩,⟨(R u60 Z2259 60),(R (R Z7076 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3352⟩,⟨⟨Z724,(R Z4632 u103 103),Z724,Z724⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5554,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2505 49),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z750 u13 13),Z4734,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5588,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z162,Z3829,Z162,Z162⟩,⟨(R u93 Z1077 93),Z4889,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R (R Z6111 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2705,(R (R Z7587 u28 28) u64 64),Z2705,Z2705⟩⟩,⟨⟨Z319,Z4102,Z319,Z319⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5197 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6643,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3008 60)⟩,⟨⟨Z521,Z4402,Z521,Z521⟩,⟨Z1440,(R (R Z5374 u84 84) u103 103),Z1440,Z1440⟩,⟨(R u106 Z2270 106),(R (R Z7127 u28 28) u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,Z4775,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5653,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3868,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1132,(R Z4943 u84 84),Z1132,Z1132⟩,⟨Z1864,(R (R Z6311 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u126 Z2769 126),(R (R Z7672 u24 24) u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z352 u103 103),Z4220,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1328 u28 28),(R Z5227 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2176 106),(R (R Z6789 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z548,Z4470,Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z5435 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2307 45),(R Z7257 u40 40),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4813,Z934,Z934⟩,⟨(R u106 Z1758 106),Z5712,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2576 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z258 14),Z4007,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1166,Z4969,Z1166,Z1166⟩,⟨Z1943,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7773 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4271 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨Z2211,(R Z6840 u40 40),Z2211,Z2211⟩,(R u127 Z3245 127)⟩,⟨⟨Z574,(R Z4521 u103 103),Z574,Z574⟩,⟨(R u29 Z1502 29),(R Z5473 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R Z4841 u103 103),Z988,Z988⟩,⟨Z1818,(R Z5823 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z7506 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4062,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,Z4997,Z1193,Z1193⟩,⟨(R Z1974 u110 110),Z6535,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u14 Z476 14),Z4330,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1391,(R Z5316 u84 84),Z1391,Z1391⟩,⟨Z2238,(R (R Z6981 u24 24) u64 64),Z2238,Z2238⟩,Z3321⟩,⟨⟨(R Z613 u80 80),(R Z4590 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1565 29),Z5526,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7417 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),Z4738,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1643,Z5599,Z1643,Z1643⟩,⟨(R u113 Z2514 113),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z166,Z3848,Z166,Z166⟩,⟨Z1095,Z4924,Z1095,Z1095⟩,⟨Z1851,(R (R Z6174 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2719 113),(R (R Z7639 u24 24) u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z4194,Z328,Z328⟩,⟨(R u29 Z1261 29),Z5209,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2095 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u127 Z3038 127)⟩,⟨⟨Z529,Z4426,Z529,Z529⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5391 u84 84) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u106 Z2279 106),(R (R Z7173 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,(R Z4788 u84 84),Z901,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3976,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,Z4952,Z1137,Z1137⟩,⟨Z1868,(R (R (R Z6319 u16 16) u40 40) u80 80),Z1868,Z1868⟩,⟨Z2779,(R (R Z7697 u28 28) u40 40),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4231,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1335,Z5236,Z1335,Z1335⟩,⟨(R (R u106 Z2184 106) u110 110),Z6799,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u126 Z3195 126)⟩,⟨⟨Z556,(R Z4483 u103 103),Z556,Z556⟩,⟨(R u93 Z1485 93),Z5444,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,⟨Z953,(R Z4818 u103 103),Z953,Z953⟩,⟨Z1773,(R Z5726 u103 103),Z1773,Z1773⟩,⟨(R u49 Z2587 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4020 u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1171 u24 24),Z4974,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1949,Z6379,Z1949,Z1949⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R Z7804 u40 40),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4284 u84 84) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z5263,Z1359,Z1359⟩,⟨Z2217,Z6863,Z2217,Z2217⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4529,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5483 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z4850,Z1005,Z1005⟩,⟨Z1826,(R Z5986 u28 28),Z1826,Z1826⟩,⟨Z2628,(R (R Z7521 u28 28) u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z299 u78 78),Z4077,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1198,Z5006,Z1198,Z1198⟩,⟨(R Z1998 u40 40),Z6546,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R (R Z2971 u42 42) u62 62)⟩,⟨⟨(R u106 Z495 106),Z4351,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1400,(R Z5330 u84 84),Z1400,Z1400⟩,⟨Z2242,(R (R Z7069 u16 16) u80 80),Z2242,Z2242⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4604,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),(R Z5534 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2478,(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),Z2478,Z2478⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4743 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,(R Z5609 u103 103),Z1654,Z1654⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3856,Z176,Z176⟩,⟨(R Z1117 u24 24),Z4928,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z6270,Z1856,Z1856⟩,⟨Z2734,(R Z7646 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z334,Z4208,Z334,Z334⟩,⟨(R u93 Z1287 93),Z5213,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z536,Z4436,Z536,Z536⟩,⟨(R (R Z1465 u84 84) u124 124),Z5419,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z7200 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z4800,Z926,Z926⟩,⟨Z1735,Z5674,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3990,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,Z4956,Z1143,Z1143⟩,⟨(R u45 Z1873 45),(R (R Z6327 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2790 56),(R Z7719 u28 28),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z383,Z4235,Z383,Z383⟩,⟨Z1343,Z5241,Z1343,Z1343⟩,⟨Z2189,(R (R Z6818 u24 24) u28 28),Z2189,Z2189⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z560,Z4495,Z560,Z560⟩,⟨(R u93 Z1490 93),Z5449,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z4827,Z979,Z979⟩,⟨Z1789,Z5755,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,Z4030,Z276,Z276⟩,⟨Z1177,(R Z4983 u103 103),Z1177,Z1177⟩,⟨Z1956,(R Z6418 u40 40),Z1956,Z1956⟩,Z2893⟩,⟨⟨(R u65 Z446 65),(R Z4295 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1381 u28 28),(R Z5277 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2223,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2223,Z2223⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z599,Z4535,Z599,Z599⟩,⟨(R u93 Z1531 93),Z5512,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3801,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,Z4859,Z1042,Z1042⟩,⟨Z1833,Z6002,Z1833,Z1833⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7550,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z308,Z4084,Z308,Z308⟩,⟨Z1230,Z5016,Z1230,Z1230⟩,⟨(R Z2002 u40 40),(R Z6567 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u126 (R u106 Z2989 106) 126)⟩,⟨⟨(R u106 Z505 106),Z4377,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1404,(R Z5352 u84 84),Z1404,Z1404⟩,⟨(R u60 Z2250 60),(R (R Z7073 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3339⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4629 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5545,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4771,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1658 u80 80),Z5620,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,(R (R Z7447 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1122,(R Z4937 u84 84),Z1122,Z1122⟩,⟨Z1860,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1860,Z1860⟩,⟨(R u56 Z2747 56),(R (R Z7660 u24 24) u40 40),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4212,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1307,Z5222,Z1307,Z1307⟩,⟨(R u106 Z2166 106),(R (R Z6784 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u60 Z3066 60)⟩,⟨⟨Z544,Z4450,Z544,Z544⟩,⟨(R u29 Z1472 29),Z5425,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),(R Z7232 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),Z4804,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z4000,Z247,Z247⟩,⟨Z1147,Z4961,Z1147,Z1147⟩,⟨(R u109 Z1906 109),(R (R Z6339 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2797 56),(R Z7733 u40 40),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z391,(R Z4260 u84 84),Z391,Z391⟩,⟨Z1348,Z5249,Z1348,Z1348⟩,⟨Z2203,(R Z6830 u28 28),Z2203,Z2203⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z564,Z4516,Z564,Z564⟩,⟨(R u93 Z1496 93),Z5458,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7313,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),Z4832,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1813 u103 103),Z5774,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z4054,Z286,Z286⟩,⟨Z1182,Z4992,Z1182,Z1182⟩,⟨Z1966,(R (R Z6502 u28 28) u40 40),Z1966,Z1966⟩,(R u113 Z2928 113)⟩,⟨⟨(R u14 Z460 14),Z4322,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1385 u28 28),(R Z5287 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2231,(R (R Z6942 u16 16) u80 80),Z2231,Z2231⟩,Z3317⟩,⟨⟨Z606,Z4567,Z606,Z606⟩,⟨(R u29 Z1554 29),Z5521,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7413 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3533⟩⟩,⟨⟨⟨Z151,Z3820,Z151,Z151⟩,⟨(R u29 Z1056 29),Z4870,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1843 u40 40),(R Z6026 u64 64),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7572 u24 24),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z315,(R Z4092 u103 103),Z315,Z315⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5030 u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2071,Z6591,Z2071,Z2071⟩,Z2999⟩,⟨⟨Z516,(R Z4390 u103 103),Z516,Z516⟩,⟨Z1409,(R (R Z5365 u84 84) u103 103),Z1409,Z1409⟩,⟨(R u60 Z2261 60),(R (R Z7078 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3355⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4673,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1606,(R Z5560 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,(R Z4735 u84 84),Z767,Z767⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5589,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7436 u16 16) u28 28) u40 40) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z163,Z3830,Z163,Z163⟩,⟨(R u93 Z1082 93),(R Z4921 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R Z7606 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z4103,Z320,Z320⟩,⟨Z1254,(R Z5198 u84 84),Z1254,Z1254⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6651 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u60 Z3009 60)⟩,⟨⟨Z522,Z4403,Z522,Z522⟩,⟨Z1442,(R Z5376 u84 84),Z1442,Z1442⟩,⟨(R u106 Z2272 106),(R Z7146 u40 40),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,(R Z4776 u103 103),Z895,Z895⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5654,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3875,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1133,(R (R Z4944 u84 84) u103 103),Z1133,Z1133⟩,⟨Z1865,(R (R Z6314 u16 16) u80 80),Z1865,Z1865⟩,⟨Z2770,(R (R Z7677 u24 24) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z353,(R Z4222 u103 103),Z353,Z353⟩,⟨(R Z1329 u28 28),Z5229,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2177 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z550,Z4471,Z550,Z550⟩,⟨(R u29 Z1481 29),Z5437,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2309 45),Z7259,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4814,Z936,Z936⟩,⟨Z1761,(R Z5717 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4008,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1167,Z4970,Z1167,Z1167⟩,⟨(R Z1945 u40 40),Z6350,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2841 56),(R (R Z7775 u40 40) u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4272 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1356,Z5259,Z1356,Z1356⟩,⟨Z2212,(R Z6848 u40 40),Z2212,Z2212⟩,(R u127 Z3246 127)⟩,⟨⟨Z580,(R Z4522 u103 103),Z580,Z580⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5475,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2393 45),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z4843,Z992,Z992⟩,⟨Z1820,(R (R Z5970 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z7510 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨Z1195,Z5002,Z1195,Z1195⟩,⟨(R Z1975 u110 110),(R Z6538 u40 40),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2946⟩,⟨⟨(R Z483 u42 42),(R Z4338 u103 103),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1394,(R Z5322 u84 84),Z1394,Z1394⟩,⟨Z2239,(R (R Z7015 u40 40) u64 64),Z2239,Z2239⟩,Z3323⟩,⟨⟨Z615,Z4601,Z615,Z615⟩,⟨(R u29 Z1567 29),Z5527,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2466,(R (R Z7419 u16 16) u80 80),Z2466,Z2466⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),Z4740,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1647,(R Z5600 u103 103),Z1647,Z1647⟩,⟨(R u113 Z2515 113),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z167,Z3850,Z167,Z167⟩,⟨Z1101,Z4925,Z1101,Z1101⟩,⟨Z1852,(R Z6191 u28 28),Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R (R Z7641 u24 24) u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z329,Z4196,Z329,Z329⟩,⟨Z1278,Z5210,Z1278,Z1278⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z530,Z4427,Z530,Z530⟩,⟨(R Z1462 u124 124),(R (R Z5392 u84 84) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u106 Z2281 106),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,(R (R Z4791 u84 84) u103 103),Z906,Z906⟩,⟨Z1712,Z5663,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3982,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1139,Z4953,Z1139,Z1139⟩,⟨Z1869,(R (R Z6322 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u126 Z2780 126),(R Z7699 u28 28),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4232,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1337,Z5237,Z1337,Z1337⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6806 u24 24),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u126 Z3197 126)⟩,⟨⟨Z557,Z4492,Z557,Z557⟩,⟨(R u93 Z1486 93),Z5445,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3726,Z88,Z88⟩,⟨Z954,Z4820,Z954,Z954⟩,⟨Z1782,(R Z5727 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z265 14),Z4026,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1172 u24 24),Z4979,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z6386,Z1951,Z1951⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7807 u40 40) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,Z5268,Z1360,Z1360⟩,⟨Z2219,Z6887,Z2219,Z2219⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4531,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u93 Z1527 93),Z5494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7404 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4851 u103 103),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1827,Z5990,Z1827,Z1827⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7532,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z300,Z4079,Z300,Z300⟩,⟨Z1199,Z5007,Z1199,Z1199⟩,⟨(R Z1999 u40 40),Z6547,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u126 (R u106 Z2978 106) 126)⟩,⟨⟨Z499,Z4352,Z499,Z499⟩,⟨Z1401,(R Z5335 u84 84),Z1401,Z1401⟩,⟨Z2247,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2247,Z2247⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4625 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5536,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2482 u110 110),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4745,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z5612,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3858,Z178,Z178⟩,⟨(R Z1118 u24 24),(R Z4929 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,(R (R Z6294 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u56 Z2737 56),(R Z7650 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z340,Z4209,Z340,Z340⟩,⟨(R u93 Z1292 93),(R Z5214 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z539,(R Z4438 u103 103),Z539,Z539⟩,⟨(R u29 Z1468 29),Z5420,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R Z7203 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,Z4801,Z927,Z927⟩,⟨(R Z1736 u42 42),Z5675,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2552 113),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3992,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,Z4957,Z1144,Z1144⟩,⟨(R u45 Z1879 45),(R (R Z6330 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2791 56),(R Z7721 u28 28),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z385,Z4236,Z385,Z385⟩,⟨Z1344,Z5242,Z1344,Z1344⟩,⟨Z2197,(R Z6823 u24 24),Z2197,Z2197⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z561,Z4496,Z561,Z561⟩,⟨(R u93 Z1491 93),Z5454,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R Z7305 u16 16) u80 80),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z4828,Z980,Z980⟩,⟨Z1799,Z5756,Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z4031,Z277,Z277⟩,⟨Z1179,Z4985,Z1179,Z1179⟩,⟨Z1960,Z6423,Z1960,Z1960⟩,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z447 65),(R Z4296 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1382 u28 28),Z5279,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2224,(R (R (R Z6935 u16 16) u28 28) u80 80),Z2224,Z2224⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z600,Z4536,Z600,Z600⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5513 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R Z4860 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z6003,Z1834,Z1834⟩,⟨(R u60 Z2648 60),(R Z7556 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z309,Z4088,Z309,Z309⟩,⟨Z1235,(R Z5021 u103 103),Z1235,Z1235⟩,⟨Z2003,(R Z6571 u40 40),Z2003,Z2003⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z506 u78 78),Z4378,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1406,(R Z5358 u84 84),Z1406,Z1406⟩,⟨Z2251,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2251,Z2251⟩,Z3341⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4630 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5546,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4772,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5626 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3863,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1125,(R Z4938 u84 84),Z1125,Z1125⟩,⟨Z1861,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1861,Z1861⟩,⟨(R u56 Z2750 56),(R (R Z7665 u24 24) u40 40),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4215,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1315,Z5224,Z1315,Z1315⟩,⟨(R u106 Z2170 106),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z545,Z4451,Z545,Z545⟩,⟨(R u29 Z1473 29),Z5426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R (R Z7237 u24 24) u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),(R Z4805 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u106 Z1753 106),Z5708,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2556 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4002,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1148,Z4966,Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R (R Z6342 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2813 u63 63),(R Z7742 u40 40),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z395,(R Z4262 u84 84),Z395,Z395⟩,⟨Z1349,(R Z5250 u103 103),Z1349,Z1349⟩,⟨Z2204,(R (R Z6831 u28 28) u40 40),Z2204,Z2204⟩,(R u127 Z3242 127)⟩,⟨⟨Z565,Z4517,Z565,Z565⟩,⟨(R (R u93 Z1499 93) u125 125),Z5459,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2382,Z7318,Z2382,Z2382⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),Z4833,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5790 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R Z7489 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z4055,Z289,Z289⟩,⟨Z1184,Z4993,Z1184,Z1184⟩,⟨Z1969,(R Z6510 u28 28),Z1969,Z1969⟩,(R u113 Z2933 113)⟩,⟨⟨(R u14 Z465 14),Z4325,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1388,Z5298,Z1388,Z1388⟩,⟨Z2235,(R (R Z6944 u16 16) u80 80),Z2235,Z2235⟩,Z3318⟩,⟨⟨Z607,Z4568,Z607,Z607⟩,⟨(R u29 Z1555 29),Z5522,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨(R u29 Z1057 29),Z4871,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1844 u40 40),(R (R Z6042 u16 16) u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7580 u28 28) u40 40),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z316,Z4099,Z316,Z316⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5031 u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2074,(R Z6603 u40 40),Z2074,Z2074⟩,(R u60 Z3002 60)⟩,⟨⟨Z517,(R Z4392 u103 103),Z517,Z517⟩,⟨Z1410,(R Z5367 u84 84),Z1410,Z1410⟩,⟨(R u60 Z2262 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3357⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4674,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5561 u103 103),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2507 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,Z4736,Z768,Z768⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5593,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z164,Z3831,Z164,Z164⟩,⟨(R u93 Z1083 93),Z4922,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z6146,Z1849,Z1849⟩,⟨(R u113 Z2713 113),Z7612,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z321,Z4104,Z321,Z321⟩,⟨(R u29 Z1255 29),(R Z5203 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2082 u120 120),Z6658,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z3025 u63 63)⟩,⟨⟨Z524,Z4404,Z524,Z524⟩,⟨Z1445,(R Z5377 u84 84),Z1445,Z1445⟩,⟨Z2275,(R (R Z7151 u40 40) u64 64),Z2275,Z2275⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z4778,Z897,Z897⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3881,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1134,(R Z4946 u84 84),Z1134,Z1134⟩,⟨Z1866,(R (R Z6315 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u126 Z2777 126),(R Z7688 u28 28),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z354,(R Z4223 u103 103),Z354,Z354⟩,⟨(R Z1330 u28 28),Z5230,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2182 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z551,Z4472,Z551,Z551⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5438,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7283,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,Z4815,Z941,Z941⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4012,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1169 u24 24),(R Z4971 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1946 u40 40),(R Z6358 u28 28),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7797 u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4275 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1357,(R Z5260 u103 103),Z1357,Z1357⟩,⟨Z2214,(R Z6856 u40 40),Z2214,Z2214⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4523 u103 103),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z4844,Z993,Z993⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4066,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1196,Z5003,Z1196,Z1196⟩,⟨(R Z1976 u110 110),Z6542,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u60 Z2950 60)⟩,⟨⟨Z488,Z4349,Z488,Z488⟩,⟨Z1395,(R Z5327 u84 84),Z1395,Z1395⟩,⟨Z2240,(R Z7042 u28 28),Z2240,Z2240⟩,Z3325⟩,⟨⟨(R Z616 u80 80),Z4602,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),Z5532,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2467,(R (R Z7421 u16 16) u80 80),Z2467,Z2467⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),Z4741,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1650,Z5602,Z1650,Z1650⟩,⟨(R u113 Z2516 113),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3854,Z172,Z172⟩,⟨Z1114,Z4926,Z1114,Z1114⟩,⟨Z1854,(R (R Z6234 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2726 113),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z331,Z4198,Z331,Z331⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6764 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z531,Z4428,Z531,Z531⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5403 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u106 Z2283 106),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R Z4793 u84 84),Z907,Z907⟩,⟨(R Z1733 u42 42),(R Z5664 u103 103),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2549 113),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3984,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨Z1870,(R (R Z6323 u16 16) u80 80),Z1870,Z1870⟩,⟨(R Z2783 u120 120),(R (R Z7706 u28 28) u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z380,Z4233,Z380,Z380⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6810 u40 40),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u126 Z3199 126)⟩,⟨⟨Z558,Z4493,Z558,Z558⟩,⟨(R u93 Z1487 93),(R Z5446 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z959,Z4821,Z959,Z959⟩,⟨Z1783,Z5738,Z1783,Z1783⟩,⟨(R u49 Z2589 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z267 14),Z4027,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1173 u24 24),Z4980,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1953,Z6387,Z1953,Z1953⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7814 u40 40) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4293 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R Z5269 u103 103),Z1375,Z1375⟩,⟨Z2220,(R (R Z6932 u16 16) u80 80),Z2220,Z2220⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z593,Z4532,Z593,Z593⟩,⟨(R u93 Z1528 93),Z5509,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4853,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1828,Z5994,Z1828,Z1828⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7537,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z304,Z4080,Z304,Z304⟩,⟨Z1200,(R Z5013 u103 103),Z1200,Z1200⟩,⟨(R Z2000 u40 40),Z6559,(R Z2000 u40 40),(R Z2000 u40 40)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u106 Z500 106),Z4370,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1402,(R Z5341 u84 84),Z1402,Z1402⟩,⟨(R u60 Z2248 60),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5537,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4746,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1656 u80 80),(R Z5617 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2520 113),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z180,Z3859,Z180,Z180⟩,⟨(R Z1119 u24 24),Z4931,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1858,(R (R Z6298 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u56 Z2738 56),(R Z7654 u24 24),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z343,Z4210,Z343,Z343⟩,⟨(R u93 Z1293 93),Z5216,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2164 106),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z3055 60)⟩,⟨⟨Z541,(R Z4439 u103 103),Z541,Z541⟩,⟨(R u29 Z1469 29),Z5421,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z7211,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,Z4802,Z928,Z928⟩,⟨(R Z1737 u42 42),(R Z5681 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2553 113),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3994,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1145,(R Z4958 u103 103),Z1145,Z1145⟩,⟨(R u45 Z1885 45),(R (R Z6335 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u56 Z2793 56),(R (R Z7722 u28 28) u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z386,(R Z4254 u84 84),Z386,Z386⟩,⟨Z1346,Z5247,Z1346,Z1346⟩,⟨Z2198,(R Z6827 u24 24),Z2198,Z2198⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨Z562,Z4513,Z562,Z562⟩,⟨(R u93 Z1493 93),Z5455,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z981,Z4829,Z981,Z981⟩,⟨Z1800,(R Z5762 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z4032,Z283,Z283⟩,⟨Z1180,Z4986,Z1180,Z1180⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,(R u49 Z2902 49)⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨(R Z1383 u28 28),Z5280,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2225,(R (R (R Z6938 u16 16) u40 40) u80 80),Z2225,Z2225⟩,(R u127 Z3300 127)⟩,⟨⟨Z601,(R Z4558 u103 103),Z601,Z601⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5515,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2435,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2435,Z2435⟩,Z3528⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨(R u29 Z1050 29),Z4863,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,Z6006,Z1838,Z1838⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7567 u24 24) u28 28),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z310,(R Z4090 u103 103),Z310,Z310⟩,⟨Z1241,Z5023,Z1241,Z1241⟩,⟨Z2067,Z6575,Z2067,Z2067⟩,(R u126 (R u106 Z2991 106) 126)⟩,⟨⟨Z512,Z4379,Z512,Z512⟩,⟨Z1407,(R Z5363 u84 84),Z1407,Z1407⟩,⟨(R u60 Z2252 60),(R (R Z7075 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3351⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4631 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5553,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2492 49),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3864,Z189,Z189⟩,⟨Z1128,(R Z4941 u84 84),Z1128,Z1128⟩,⟨Z1862,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1862,Z1862⟩,⟨(R Z2759 u62 62),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z350 u103 103),Z4216,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨(R u106 Z2171 106),(R (R Z6786 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z546,Z4452,Z546,Z546⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),(R Z7242 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),Z4807,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z1755 106),(R Z5709 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2557 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4005,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1160,Z4967,Z1160,Z1160⟩,⟨Z1924,(R (R Z6343 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u127 Z2828 127),(R Z7769 u40 40),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z398,(R Z4269 u84 84),Z398,Z398⟩,⟨Z1353,Z5252,Z1353,Z1353⟩,⟨Z2209,(R Z6833 u28 28),Z2209,Z2209⟩,(R u127 Z3243 127)⟩,⟨⟨Z567,Z4518,Z567,Z567⟩,⟨Z1500,(R Z5465 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R (R Z7352 u28 28) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),Z4838,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1815,(R Z5791 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z7494,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z4056,Z292,Z292⟩,⟨Z1186,(R Z4994 u103 103),Z1186,Z1186⟩,⟨(R Z1971 u110 110),(R (R Z6530 u28 28) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u14 Z470 14),Z4326,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1389,(R Z5314 u84 84),Z1389,Z1389⟩,⟨Z2236,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2236,Z2236⟩,Z3319⟩,⟨⟨Z611,Z4571,Z611,Z611⟩,⟨(R u29 Z1556 29),Z5523,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3536⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,⟨(R u93 Z1070 93),(R Z4877 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z6078,Z1845,Z1845⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7582 u28 28),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z317,Z4100,Z317,Z317⟩,⟨(R Z1251 u120 120),Z5042,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6606 u40 40),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u60 Z3003 60)⟩,⟨⟨Z518,Z4399,Z518,Z518⟩,⟨Z1411,(R Z5368 u84 84),Z1411,Z1411⟩,⟨(R Z2264 u42 42),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3359⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4675,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5572,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33948 ok33948)
