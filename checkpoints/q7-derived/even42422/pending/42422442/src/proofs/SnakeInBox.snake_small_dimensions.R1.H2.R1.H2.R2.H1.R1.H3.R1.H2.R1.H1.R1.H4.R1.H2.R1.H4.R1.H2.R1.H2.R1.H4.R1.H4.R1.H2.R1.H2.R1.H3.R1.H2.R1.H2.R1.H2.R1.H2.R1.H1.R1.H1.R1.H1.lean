import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s20521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783713199668314128) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 7674512144379207122956) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5839167571) (lf 136905775538359)) (node (node (lf 11342520453) (lf 6715371534432717832222) (lf 11342520453) (lf 11342520453)) (node (lf 4362526773) (lf 108862657576996) (lf 4362526773) (lf 4362526773)) (lf 761933) (lf 3277079)) (node (node (lf 14295408787) (lf 9297942734051098345516) (lf 14295408787) (lf 14295408787)) (lf 1663171) (lf 15369543845) (lf 3539291)) (node (node (lf 125906229469349) (lf 9150593965840568942644) (lf 125906229469349) (lf 125906229469349)) (lf 15772262603) (lf 909415) (lf 819747502097350696))) (node (node (node (lf 1597579) (lf 819749693805658128) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 7674512145478718750734) (lf 855780147877691534) (lf 855780147877691534)) (lf 117112149942421) (lf 16712130805)) (node (node (lf 1140957189) (lf 8264925058224903012382) (lf 1140957189) (lf 1140957189)) (node (lf 1564861) (lf 130855037943876) (lf 1564861) (lf 1564861)) (lf 15101321431) (lf 3162407)) (node (node (lf 12282224791) (lf 105564659515436) (lf 12282224791) (lf 12282224791)) (lf 8412634141899923931268) (lf 16577781959) (lf 3408241)) (node (node (lf 127005875364007) (lf 7822338327135587500096) (lf 127005875364007) (lf 127005875364007)) (lf 130305886871693) (lf 1990771) (lf 13087637548))) (node (node (node (lf 11074183301) (lf 12080021520) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 127552879132686) (lf 1482805) (lf 1482805)) (lf 118211661586583) (lf 16980385985)) (node (node (lf 1140973575) (lf 109961766567966) (lf 1140973575) (lf 1140973575)) (node (lf 1024061) (lf 134155988795496) (lf 1024061) (lf 1024061)) (lf 106994141370981130044981282) (lf 3350935)) (node (node (lf 10067542152) (lf 9150404811357684154414) (lf 10067542152) (lf 10067542152)) (lf 1035945575395639430) (lf 136904835670185) (lf 3441021)) (node (node (lf 57727112224777) (lf 117661435084876) (lf 57727112224777) (lf 57727112224777)) (lf 7449747471) (lf 68727597867061) (lf 954870335600754742))) (node (node (node (lf 13355786375) (lf 13422362640) (lf 13355786375) (lf 13355786375)) (node (lf 1098977826827436180) (lf 90170020102166) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1827037) (lf 3482023)) (node (node (lf 44531361882121) (lf 95668786282536) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953575583) (lf 130855172161606) (lf 12953575583) (lf 12953575583)) (lf 7315726437) (lf 3375437)) (node (node (lf 15033958558) (lf 9298276001523035996206) (lf 15033958558) (lf 15033958558)) (lf 110514274869385) (lf 8389501005) (lf 138546786885648)) (node (node (lf 11745452171) (lf 90169080578056) (lf 11745452171) (lf 11745452171)) (lf 5436448841) (lf 136905641074869) (lf 13691543628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954849988058529808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 7674593209172499939340) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14295916691) (lf 135805995245751)) (node (node (lf 1138699) (lf 92369580261406) (lf 1138699) (lf 1138699)) (node (lf 8120705079) (lf 1359910) (lf 8120705079) (lf 8120705079)) (lf 16980386013) (lf 3473693)) (node (node (lf 14295670933) (lf 8264952087519248678956) (lf 14295670933) (lf 14295670933)) (lf 97926681079912863791333380) (lf 7047274535) (lf 3473761)) (node (node (lf 8412526037914533249156) (lf 9150449851752004452406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1679437) (lf 131407344877742) (lf 1134999476013858856))) (node (node (node (lf 1409392645) (lf 1135001672419213328) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 91268994875406) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1098999269653364932) (lf 136905708437736)) (node (node (lf 3020005381) (lf 7822230222052832739358) (lf 3020005381) (lf 3020005381)) (node (lf 1564843) (lf 134153707094086) (lf 1564843) (lf 1564843)) (lf 1585320401457348688) (lf 3375405)) (node (node (lf 14429905047) (lf 112161729380396) (lf 14429905047) (lf 14429905047)) (lf 5839069255) (lf 1908841) (lf 3359091)) (node (node (lf 8486285992611741450374) (lf 8265096213702441074752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 130306155323533) (lf 16443662547) (lf 13087653934))) (node (node (node (lf 1105927) (lf 1116992771199516688) (lf 1105927) (lf 1105927)) (node (lf 7852171285) (lf 135249460641806) (lf 7852171285) (lf 7852171285)) (lf 135804116066455) (lf 16644833472)) (node (node (lf 2080497675) (lf 9150539910550412492830) (lf 2080497675) (lf 2080497675)) (node (lf 12685058221) (lf 108864805060676) (lf 12685058221) (lf 12685058221)) (lf 1876163) (lf 3506497)) (node (node (lf 156136825651212) (lf 105564793733166) (lf 156136825651212) (lf 156136825651212)) (lf 40136939708425) (lf 1117020816129196200) (lf 3383707)) (node (node (lf 128104447402121) (lf 8265105231896812109908) (lf 128104447402121) (lf 128104447402121)) (lf 12322920488879407022094) (lf 112434676557187077582389300) (lf 1135012670153392192))) (node (node (node (lf 11208417415) (lf 1135019264605519888) (lf 11208417415) (lf 11208417415)) (node (lf 3691307031) (lf 1228822) (lf 3691307031) (lf 3691307031)) (lf 1827019) (lf 3211529)) (node (node (lf 1543675923) (lf 7527172394363048755240) (lf 1543675923) (lf 1543675923)) (node (lf 864796144030826654) (lf 130855843250256) (lf 864796144030826654) (lf 864796144030826654)) (lf 7852564549) (lf 3539277)) (node (node (lf 1351843) (lf 100067638165556) (lf 1351843) (lf 1351843)) (lf 128107132035269) (lf 110016824868412175078228012) (lf 548880)) (node (node (lf 1417261) (lf 127552476479496) (lf 1417261) (lf 1417261)) (lf 5436448785) (lf 9298276040563618513108) (lf 1135023665269669972)))) (node (node (node (node (lf 1335429) (lf 810740295393411088) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 107761535320076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 8929188018558074372242) (lf 1117028513516011702)) (node (node (lf 13624254603) (lf 7379472335485979164702) (lf 13624254603) (lf 13624254603)) (node (lf 8120606761) (lf 108862791794726) (lf 8120606761) (lf 8120606761)) (lf 1135030266232471756) (lf 3408159)) (node (node (lf 30238650327047) (lf 8264961094718503436332) (lf 30238650327047) (lf 30238650327047)) (lf 125907840344261) (lf 6912794663) (lf 3162467)) (node (node (lf 88859811120682653817520134) (lf 112162400469046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 59928820162573) (lf 7449976937) (lf 819749701120606252))) (node (node (node (lf 4630814725) (lf 954858784151683088) (lf 4630814725) (lf 4630814725)) (node (lf 7717937171) (lf 1163278) (lf 7717937171) (lf 7717937171)) (lf 9003002017000365523092) (lf 1711436585126035516)) (node (node (lf 112711552835717) (lf 7084369466302363254814) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575917) (lf 130855843250256) (lf 4362575917) (lf 4362575917)) (lf 193520556802128) (lf 3506479)) (node (node (lf 100615985488007) (lf 9150593961442522431532) (lf 100615985488007) (lf 100615985488007)) (lf 98531217821732469624815622) (lf 7047028777) (lf 3277173)) (node (node (lf 2751782949) (lf 123158187999296) (lf 2751782949) (lf 2751782949)) (lf 8707854109071898132676) (lf 16309182643) (lf 954862087988478004))) (node (node (node (lf 4764803079) (lf 918839882200645648) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 1212436) (lf 134702322573477) (lf 134702322573477)) (lf 1108003719927611542) (lf 3195139)) (node (node (lf 783713206178758790) (lf 9298167906335885885470) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592311) (lf 127556503011396) (lf 4362592311) (lf 4362592311)) (lf 1892547) (lf 3195205)) (node (node (lf 1288081174635470862) (lf 8265096203806836424750) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 57729796874309) (lf 15906726091) (lf 98966985670672)) (node (node (lf 127554691580040) (lf 138552693194836) (lf 127554691580040) (lf 127554691580040)) (lf 5436448785) (lf 139104664576213) (lf 918844288233209928))) (node (node (node (lf 1122313) (lf 14362001424) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 127553416003606) (lf 135801968418983) (lf 135801968418983)) (lf 6510321749) (lf 3408145)) (node (node (lf 945853788350218387) (lf 8265105207707556298792) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1581245) (lf 130857453863016) (lf 1581245) (lf 1581245)) (lf 16443580645) (lf 3375445)) (node (node (lf 1351717) (lf 9150449850652492824628) (lf 1351717) (lf 1351717)) (lf 1044949476249747652) (lf 139104127590605) (lf 1008913529518686238)) (node (node (lf 11068532857727317475340) (lf 7674737322161552801800) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6510223377) (lf 9298262528114529304756) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 1008898681950502928) (lf 1335431) (lf 1335431)) (node (lf 105015105872015) (lf 9076734909961325903884) (lf 105015105872015) (lf 105015105872015)) (lf 64327135043605) (lf 2039929)) (node (node (lf 909820592747806859) (lf 8264916051025648255006) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 516157) (lf 130853024677926) (lf 516157) (lf 516157)) (lf 6510338079) (lf 3178789)) (node (node (lf 10671546515) (lf 7896071249239915102252) (lf 10671546515) (lf 10671546515)) (lf 125908377247941) (lf 15638257831) (lf 3211625)) (node (node (lf 127005338443943) (lf 123157516910646) (lf 127005338443943) (lf 127005338443943)) (lf 100344827939109294114947084) (lf 202317522370664) (lf 954870334929666092))) (node (node (node (lf 13221568645) (lf 864790088797028368) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 8781532962685419290638) (lf 12282388627) (lf 12282388627)) (lf 12618104422856248672326) (lf 16980484285)) (node (node (lf 112161729912964) (lf 9150449838557864919070) (lf 112161729912964) (lf 112161729912964)) (node (lf 499765) (lf 1998964) (lf 499765) (lf 499765)) (lf 15101305041) (lf 3211577)) (node (node (lf 1237141) (lf 138550008840236) (lf 1237141) (lf 1237141)) (lf 1035945575462789314) (lf 128108608430249) (lf 3219847)) (node (node (lf 7046766631) (lf 123158724870216) (lf 7046766631) (lf 7046766631)) (lf 8707854107422429315212) (lf 66528306159701) (lf 1135006073083625524))) (node (node (node (lf 4765048839) (lf 12885426192) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 127553281785876) (lf 134702322458773) (lf 134702322458773)) (lf 761931) (lf 3318163)) (node (node (lf 95668115988614) (lf 138549069316126) (lf 95668115988614) (lf 95668115988614)) (node (lf 4228309023) (lf 8560226107782356140102) (lf 4228309023) (lf 4228309023)) (lf 1990851) (lf 3211591)) (node (node (lf 999903581552427150) (lf 8265105211006091182126) (lf 999903581552427150) (lf 999903581552427150)) (lf 12101532530700077023300) (lf 1941613) (lf 112163272884240)) (node (node (lf 90068884478223274941366282) (lf 138553498501216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 794705) (lf 139104933028053) (lf 1008918477656555596))) (node (node (node (lf 9740061023700435124228) (lf 16643981328) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1107989974220161190) (lf 91270471270436) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6241820749) (lf 3195157)) (node (node (lf 3556941829) (lf 6715398563727063498796) (lf 3556941829) (lf 3556941829)) (node (lf 614467) (lf 135256305746036) (lf 614467) (lf 614467)) (lf 15906676933) (lf 3359063)) (node (node (lf 99517413531813) (lf 112162266251316) (lf 99517413531813) (lf 99517413531813)) (lf 1044949476249731208) (lf 1135037413930598604) (lf 10940039198)) (node (node (lf 130303739125925) (lf 8707800026287440527368) (lf 130303739125925) (lf 130303739125925)) (lf 15034097868) (lf 66528440377399) (lf 16912769148))))) (node (node (node (node (node (lf 155653) (lf 819741997224149008) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 81373255860236) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7718215763) (lf 136905775440087)) (node (node (lf 13490004101) (lf 7084306415907579953182) (lf 13490004101) (lf 13490004101)) (node (lf 3691421737) (lf 114360215797796) (lf 3691421737) (lf 3691421737)) (lf 1024093) (lf 3375389)) (node (node (lf 117110136283283) (lf 95669054717996) (lf 117110136283283) (lf 117110136283283)) (lf 1728707) (lf 1892455) (lf 3318163)) (node (node (lf 99517413499013) (lf 123157382692916) (lf 99517413499013) (lf 99517413499013)) (lf 13758980235) (lf 7449927727) (lf 864783498371137576))) (node (node (node (lf 1597587) (lf 864785690750451728) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 81373390077966) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 134705007206597) (lf 136905775554793)) (node (node (lf 3020038157) (lf 9150368773764572102686) (lf 3020038157) (lf 3020038157)) (node (lf 1548467) (lf 114362497499206) (lf 1548467) (lf 1548467)) (lf 14967038111) (lf 3260711)) (node (node (lf 14429708439) (lf 109962706092076) (lf 14429708439) (lf 14429708439)) (lf 8412670170696942895236) (lf 16577781927) (lf 3457393)) (node (node (lf 127005338427527) (lf 7896125303430559924288) (lf 127005338427527) (lf 127005338427527)) (lf 130306155323589) (lf 7852679219) (lf 954870335063883822))) (node (node (node (lf 13221666949) (lf 954863182198259728) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 129751902421006) (lf 29140480991253) (lf 29140480991253)) (lf 135804116164759) (lf 16913465568)) (node (node (lf 25840603766799) (lf 7822338308443889827870) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953559221) (lf 130857722298476) (lf 12953559221) (lf 12953559221)) (lf 1892581) (lf 3375425)) (node (node (lf 156134677839884) (lf 9297978763947629002798) (lf 156134677839884) (lf 156134677839884)) (lf 1646665) (lf 1117020816129425608) (lf 3473789)) (node (node (lf 7046766601) (lf 123158993305676) (lf 7046766601) (lf 7046766601)) (lf 7449698375) (lf 66528305913909) (lf 12215148598))) (node (node (node (lf 10134610055) (lf 954875276826345488) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 91269531746326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810643) (lf 3514795)) (node (node (lf 1225023080250851340) (lf 9150395800859894513704) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819292335) (lf 134153707094086) (lf 12819292335) (lf 12819292335)) (lf 7047258181) (lf 3391821)) (node (node (lf 303139) (lf 136351119769646) (lf 303139) (lf 303139)) (lf 128107132035271) (lf 8389500973) (lf 138549404860432)) (node (node (lf 15772016811) (lf 91268592222216) (lf 15772016811) (lf 15772016811)) (lf 44535388905489) (lf 139104664461525) (lf 13691805772)))) (node (node (node (node (lf 1106053) (lf 1116979577059786768) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 114358605185036) (lf 1433647) (lf 1433647)) (lf 16309215443) (lf 135805189939383)) (node (node (lf 1006739467) (lf 6420241643651337650206) (lf 1006739467) (lf 1006739467)) (node (lf 8120623145) (lf 127554489745446) (lf 8120623145) (lf 8120623145)) (lf 14832804045) (lf 3490077)) (node (node (lf 954862087049461892) (lf 9297969755648862617644) (lf 954862087049461892) (lf 954862087049461892)) (lf 97926681115941660810297348) (lf 7449927751) (lf 3490145)) (node (node (lf 8412526040113556504708) (lf 105565330604086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 42336231399437) (lf 16040935598) (lf 11275624488))) (node (node (node (lf 4630618117) (lf 11543085072) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 7674593210272011567118) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 990909030104334484) (lf 2072701)) (node (node (lf 5167751181) (lf 9150395795362336374814) (lf 5167751181) (lf 5167751181)) (node (lf 1466539) (lf 1704016) (lf 1466539) (lf 1466539)) (lf 193520556818524) (lf 3391789)) (node (node (lf 100615985488019) (lf 8265096202707324796972) (lf 100615985488019) (lf 100615985488019)) (lf 6912925767) (lf 8121032807) (lf 3391859)) (node (node (lf 8486322021408760414342) (lf 116561118134336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 130306960629957) (lf 16443662515) (lf 819754099167117364))) (node (node (node (lf 1006706695) (lf 1135007169977434128) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 7231862348601457147924) (lf 64324987297813) (lf 64324987297813)) (lf 1108007568553951430) (lf 138555109933248)) (node (node (lf 3154370575) (lf 9298113863140357341214) (lf 3154370575) (lf 3154370575)) (node (lf 16980091061) (lf 114362363281476) (lf 16980091061) (lf 16980091061)) (lf 1876131) (lf 3522881)) (node (node (lf 1288063580368977934) (lf 9150485876150976970798) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 57729796874311) (lf 1117020815994978472) (lf 116561319460899)) (node (node (lf 128104447385737) (lf 117661971955796) (lf 128104447385737) (lf 128104447385737)) (lf 1712209) (lf 112434528969722038816768052) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 13690830864) (lf 13355901063) (lf 13355901063)) (node (lf 7986405415) (lf 135249997512726) (lf 7986405415) (lf 7986405415)) (lf 1728715) (lf 3293449)) (node (node (lf 3422740499) (lf 8265042157312772997160) (lf 3422740499) (lf 3422740499)) (node (lf 1581121) (lf 134154378182736) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 3359055)) (node (node (lf 1368227) (lf 7527136372163099492404) (lf 1368227) (lf 1368227)) (lf 114912455598217) (lf 139104127639757) (lf 1597456)) (node (node (lf 59926403964941) (lf 130851011411976) (lf 59926403964941) (lf 59926403964941)) (lf 6510223433) (lf 9298276040563618513076) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 819747494782369808) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 108861046964236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1744981) (lf 9150697582724241866934)) (node (node (lf 11476787339) (lf 7527046288075924013086) (lf 11476787339) (lf 11476787339)) (node (lf 8120705065) (lf 114360350015526) (lf 8120705065) (lf 8120705065)) (lf 1826911) (lf 3440927)) (node (node (lf 47832447049751) (lf 9297978762848117375020) (lf 47832447049751) (lf 47832447049751)) (lf 112713432342661) (lf 16040927463) (lf 3195235)) (node (node (lf 88859811120685952352403462) (lf 116560447045686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928551661581) (lf 7449976913) (lf 864785697394393132))) (node (node (node (lf 9463472261) (lf 1116988373152940048) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 127552879132686) (lf 12282405043) (lf 12282405043)) (lf 1098999269653250196) (lf 14020088509751603462204)) (node (node (lf 94567463469188) (lf 9150404802561591132190) (lf 94567463469188) (lf 94567463469188)) (node (lf 532541) (lf 1900648) (lf 532541) (lf 532541)) (lf 15101321425) (lf 3522863)) (node (node (lf 118209782210711) (lf 9298167914032467279916) (lf 118209782210711) (lf 118209782210711)) (lf 127008023060679) (lf 108807751456828358694338600) (lf 3309941)) (node (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (lf 8117504253868195217548) (lf 1108019665060905138) (lf 954870335466537012))) (node (node (node (lf 1543626759) (lf 954868679756480528) (lf 1543626759) (lf 1543626759)) (node (lf 134702322573461) (lf 7674737328758622568468) (lf 134702322573461) (lf 134702322573461)) (lf 1108007568553853078) (lf 3219847)) (node (node (lf 86871016292486) (lf 123155906297886) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362592303) (lf 129755526299716) (lf 4362592303) (lf 4362592303)) (lf 1892515) (lf 3260741)) (node (node (lf 10671546511) (lf 9150539919346505515054) (lf 10671546511) (lf 10671546511)) (lf 44535120437257) (lf 15906726059) (lf 100066497314832)) (node (node (lf 127554691563656) (lf 123159664394326) (lf 127554691563656) (lf 127554691563656)) (lf 6510223433) (lf 139104664576181) (lf 954873085252239432))) (node (node (node (lf 22541129293831) (lf 1117015860944044048) (lf 22541129293831) (lf 22541129293831)) (node (lf 105015642742935) (lf 129752439291926) (lf 105015642742935) (lf 105015642742935)) (lf 6510321741) (lf 3457297)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 134155988795496) (lf 1597507) (lf 1597507)) (lf 15638241477) (lf 3391829)) (node (node (lf 29140078370853) (lf 9298023803242437673012) (lf 29140078370853) (lf 29140078370853)) (lf 936859236700815496) (lf 139104127590573) (lf 1116982328389730334)) (node (node (lf 11068532865973856059404) (lf 108860778528776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 123709085556937) (lf 9298276040562678857908) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 11274616848) (lf 1597575) (lf 1597575)) (node (lf 131404458746023) (lf 127552744914956) (lf 131404458746023) (lf 131404458746023)) (lf 12544308438262509879364) (lf 8121147509)) (node (node (lf 1155085) (lf 9150359766565317345310) (lf 1155085) (lf 1155085)) (node (lf 499755) (lf 1605700) (lf 499755) (lf 499755)) (lf 778327) (lf 3195173)) (node (node (lf 12282159251) (lf 8265006130714777223212) (lf 12282159251) (lf 12282159251)) (lf 117111747289221) (lf 16577847527) (lf 3309929)) (node (node (lf 100616656707719) (lf 136351656640566) (lf 100616656707719) (lf 100616656707719)) (lf 114912724082885) (lf 202317522370640) (lf 1116999921515298860))) (node (node (node (lf 10000375941) (lf 918833285130780688) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 108861181181966) (lf 16308953267) (lf 16308953267)) (lf 12617996332616565440534) (lf 1139544861982818492)) (node (node (lf 1171471) (lf 9298023791147809767454) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 2015350) (lf 8389107765) (lf 8389107765)) (lf 1843421) (lf 3359035)) (node (node (lf 10134659209) (lf 9297969756748374245422) (lf 10134659209) (lf 10134659209)) (lf 963880284776317062) (lf 136904835899593) (lf 3375485)) (node (node (lf 57727112241161) (lf 8265096220299510841420) (lf 57727112241161) (lf 57727112241161)) (lf 8707854109071898083468) (lf 68727329415253) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 918844280247222288) (lf 9597689991) (lf 9597689991)) (node (lf 846776247694688404) (lf 129752305074196) (lf 846776247694688404) (lf 846776247694688404)) (lf 778315) (lf 3326211)) (node (node (lf 9346855575561) (lf 94569274638376) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228243487) (lf 9002947965552190685254) (lf 4228243487) (lf 4228243487)) (lf 1990819) (lf 3260743)) (node (node (lf 1581215) (lf 117659421818926) (lf 1581215) (lf 1581215)) (lf 12101532530700077006856) (lf 8389501035) (lf 116561319460880)) (node (node (lf 11745468587) (lf 76974940848136) (lf 11745468587) (lf 11745468587)) (lf 6510223377) (lf 139104933028021) (lf 1008918479804039244))) (node (node (node (lf 9740205152082650513412) (lf 16912449552) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107989974220161174) (lf 91270471270436) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 8389369941) (lf 3277077)) (node (node (lf 5704687637) (lf 7822203208151649861676) (lf 5704687637) (lf 5704687637)) (lf 680003) (lf 15906676901) (lf 3424599)) (node (node (lf 95119098552453) (lf 116560312827956) (lf 95119098552453) (lf 95119098552453)) (lf 1663051) (lf 1135037413930598572) (lf 10603749406)) (node (node (lf 130304812884133) (lf 8781587002582412951560) (lf 130304812884133) (lf 130304812884133)) (lf 15034097864) (lf 66528440148023) (lf 16913031292))))) (node (node (node (node (node (lf 548871) (lf 864777994168942608) (lf 548871) (lf 548871)) (node (lf 1062952877763674252) (lf 90169349013516) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14430150867) (lf 136905775440055)) (node (node (lf 13490266249) (lf 8264898036627138740254) (lf 13490266249) (lf 13490266249)) (node (lf 8120623157) (lf 127554355527716) (lf 8120623157) (lf 8120623157)) (lf 15101305045) (lf 3391773)) (node (node (lf 12147925125) (lf 7084360466799689891884) (lf 12147925125) (lf 12147925125)) (lf 1613893) (lf 7449944167) (lf 3375457)) (node (node (lf 125906229502117) (lf 136351522422836) (lf 125906229502117) (lf 125906229502117)) (lf 15772246155) (lf 909359) (lf 954870334661230632))) (node (node (node (lf 7158066364012550996100) (lf 954857684640038928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 82472901722126) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 121510330671253) (lf 16712130793)) (node (node (lf 5167521805) (lf 9297942726354516951070) (lf 5167521805) (lf 5167521805)) (node (lf 1548459) (lf 1622086) (lf 1548459) (lf 1548459)) (lf 1843297) (lf 3326247)) (node (node (lf 12282159239) (lf 8265060173910305767468) (lf 12282159239) (lf 12282159239)) (lf 8412670172895966150788) (lf 15503777959) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 112163071557696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 114912724033677) (lf 13651122103080490516530) (lf 1116999921649516590))) (node (node (node (lf 13221798021) (lf 963870381587218448) (lf 13221798021) (lf 13221798021)) (node (lf 3557072917) (lf 130851414065166) (lf 3557072917) (lf 3557072917)) (lf 135804653068487) (lf 16913465536)) (node (node (lf 2080514063) (lf 9150503881753393463326) (lf 2080514063) (lf 2080514063)) (node (lf 12953559213) (lf 134156391448686) (lf 12953559213) (lf 12953559213)) (lf 1925349) (lf 3408193)) (node (node (lf 156136825323532) (lf 100067235512366) (lf 156136825323532) (lf 156136825323532)) (lf 44535120453701) (lf 1117020816129425576) (lf 3506557)) (node (node (lf 92919941079177) (lf 136353133035596) (lf 92919941079177) (lf 92919941079177)) (lf 12322848423588385046542) (lf 68727329300565) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 1008918473160097808) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319459988) (lf 91269531746326) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1810635) (lf 3547567)) (node (node (lf 1225023080250851336) (lf 8264961092519480180776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12819292319) (lf 127557308317776) (lf 12819292319) (lf 12819292319)) (lf 7047258149) (lf 3457357)) (node (node (lf 319523) (lf 138550143057966) (lf 319523) (lf 319523)) (lf 114912455614601) (lf 7315497005) (lf 286736)) (node (node (lf 15771984011) (lf 114358336749576) (lf 15771984011) (lf 15771984011)) (lf 6510223437) (lf 139104664461493) (lf 1008922877850550356)))) (node (node (node (node (lf 1138821) (lf 1134993975837704208) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 1146892) (lf 61026049777679) (lf 61026049777679)) (lf 14430134419) (lf 1117028513516142806)) (node (node (lf 9597722763) (lf 6641602572536254922782) (lf 9597722763) (lf 9597722763)) (node (lf 4362510377) (lf 134151559610406) (lf 4362510377) (lf 4362510377)) (lf 16980353237) (lf 3522845)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (lf 97926681115943859833552900) (lf 7449927719) (lf 3514795)) (node (node (lf 1368103) (lf 7822338321638029361206) (lf 1368103) (lf 1368103)) (lf 59928820162629) (lf 16040902830) (lf 13087604776))) (node (node (node (lf 2483200005) (lf 810743593928343568) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 91268994875406) (lf 1466419) (lf 1466419)) (lf 1098999269653364884) (lf 1711436585663037532)) (node (node (lf 81000834017446539126980612) (lf 9297969747952281223198) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104466222563498) (lf 127557308317776) (lf 104466222563498) (lf 104466222563498)) (lf 1585320401457348688) (lf 3457325)) (node (node (lf 118208171532435) (lf 116559775957036) (lf 118208171532435) (lf 118208171532435)) (lf 5839052807) (lf 8121032777) (lf 3506547)) (node (node (lf 8486322024707295297670) (lf 117660629778496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 121509793800333) (lf 16577880275) (lf 864790088797028387))) (node (node (node (lf 1543577607) (lf 12214255632) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025196665124454420) (lf 90169885884436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 999917328870719638) (lf 3162371)) (node (node (lf 96217938911371) (lf 116558836432926) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980091053) (lf 8560226106682844512324) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3547567)) (node (node (lf 1288081172555022350) (lf 9150503890549486485550) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 44535120453641) (lf 7449976939) (lf 92369915805712)) (node (node (lf 92919873962120) (lf 9298167936022699835476) (lf 92919873962120) (lf 92919873962120)) (lf 6510223437) (lf 136905641320661) (lf 12885450816))) (node (node (node (lf 13356032135) (lf 1135023662652096528) (lf 13356032135) (lf 13356032135)) (node (lf 7986405399) (lf 108861718052886) (lf 7986405399) (lf 7986405399)) (lf 122060556353738) (lf 3178765)) (node (node (lf 12013707411) (lf 112161460944936) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028284) (lf 135253889826896) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 3457359)) (node (node (lf 1400995) (lf 7896071253637961613364) (lf 1400995) (lf 1400995)) (lf 128106595131529) (lf 139104127639725) (lf 756694358199435294)) (node (node (lf 11068316684945203691532) (lf 7674728314962298044424) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53331750363153) (lf 9298276040563618382004) (lf 1117015865977405536)))) (node (node (node (node (lf 1138823) (lf 900812289282998288) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 114358605185036) (lf 96218744414351) (lf 96218744414351)) (lf 46734814781461) (lf 1117028512710705334)) (node (node (lf 13624270987) (lf 7822194193255813709854) (lf 13624270987) (lf 13624270987)) (node (lf 1405189058061565992) (lf 127554489745446) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 6510338135) (lf 3473695)) (node (node (lf 47832446984199) (lf 100067101294636) (lf 47832446984199) (lf 47832446984199)) (lf 125908377215173) (lf 16577798375) (lf 3309923)) (node (node (lf 100617059377319) (lf 117659958689846) (lf 100617059377319) (lf 100617059377319)) (lf 100344827939109294114947140) (lf 7449944145) (lf 900827139401121836))) (node (node (node (lf 10000343173) (lf 1135002771930857488) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 130851414065166) (lf 12148170899) (lf 12148170899)) (lf 1761367) (lf 16980549869)) (node (node (lf 112159649513604) (lf 9297978755151535980574) (lf 112159649513604) (lf 112159649513604)) (node (lf 8389140541) (lf 1933420) (lf 8389140541) (lf 8389140541)) (lf 15101321425) (lf 3424565)) (node (node (lf 118209782145159) (lf 123156845821996) (lf 118209782145159) (lf 118209782145159)) (lf 118210990497927) (lf 136904835915977) (lf 3449251)) (node (node (lf 57727112241189) (lf 138551351017536) (lf 57727112241189) (lf 57727112241189)) (lf 8707800064226900869260) (lf 2007157) (lf 1008913530995081268))) (node (node (node (lf 2617434119) (lf 1116998268757737488) (lf 2617434119) (lf 2617434119)) (node (lf 103915996881045) (lf 108861583835156) (lf 103915996881045) (lf 103915996881045)) (lf 778333) (lf 3260675)) (node (node (lf 95667109314694) (lf 9298275992726942973982) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592287) (lf 130855037943876) (lf 4362592287) (lf 4362592287)) (lf 1990891) (lf 3293509)) (node (node (lf 12819095695) (lf 9298113871936450363438) (lf 12819095695) (lf 12819095695)) (lf 57729259970569) (lf 16040943819) (lf 105564055535632)) (node (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (lf 663625) (lf 134706483601589) (lf 1008916280780783688))) (node (node (node (lf 40133315338247) (lf 15033171984) (lf 40133315338247) (lf 40133315338247)) (node (lf 135802505322663) (lf 130851950936086) (lf 135802505322663) (lf 135802505322663)) (lf 8389402717) (lf 3522833)) (node (node (lf 3556941843) (lf 136350717116456) (lf 3556941843) (lf 3556941843)) (node (lf 565315) (lf 135255500439656) (lf 565315) (lf 565315)) (lf 15638241445) (lf 3424597)) (node (node (lf 88255274414891845003001860) (lf 105565196386356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1044945627757707400) (lf 130307497500845) (lf 1134996726899245086)) (node (node (lf 11068532865973856010252) (lf 114358336749576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 123159329734856) (lf 2023543) (lf 1135043456478969976)))) (node (node (node (node (lf 1204363) (lf 783720896249823248) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 129751768203276) (lf 131403384938639) (lf 131403384938639)) (lf 12544308438262509879316) (lf 8121147497)) (node (node (lf 1140957195) (lf 9297933719155262193694) (lf 1140957195) (lf 1140957195)) (node (lf 516139) (lf 127556503011396) (lf 516139) (lf 516139)) (lf 6376054815) (lf 3260709)) (node (node (lf 14429642899) (lf 9150449846254446313516) (lf 14429642899) (lf 14429642899)) (lf 8412670172896167502018) (lf 16040911047) (lf 3195245)) (node (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 130305886871749) (lf 202317522337872) (lf 1135014320024813612))) (node (node (node (lf 11074117765) (lf 954862082686615568) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 114358739402766) (lf 16308920467) (lf 16308920467)) (lf 12618104422856248672278) (lf 16980582625)) (node (node (lf 17043571204107) (lf 105563719991326) (lf 17043571204107) (lf 17043571204107)) (node (lf 499757) (lf 129757942218856) (lf 499757) (lf 499757)) (lf 1843409) (lf 3391803)) (node (node (lf 1237129) (lf 98967723868206) (lf 1237129) (lf 1237129)) (lf 1035937878814244998) (lf 136904835899561) (lf 3391869)) (node (node (lf 2751766537) (lf 116561923440716) (lf 2751766537) (lf 2751766537)) (lf 7449747527) (lf 68727329415221) (lf 13087703092))) (node (node (node (lf 10134560903) (lf 1008916274136809488) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319574692) (lf 130851816718356) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 680011) (lf 3416479)) (node (node (lf 44531361898509) (lf 8264925063722461151272) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953575607) (lf 127556637229126) (lf 12953575607) (lf 12953575607)) (lf 1597603) (lf 3342663)) (node (node (lf 1843359) (lf 9298167915131978907694) (lf 1843359) (lf 1843359)) (lf 114912455614661) (lf 7315742765) (lf 123158389325840)) (node (node (lf 11611234443) (lf 7674476113383164837896) (lf 11611234443) (lf 11611234443)) (lf 663569) (lf 136905641205973) (lf 1117004870861127756))) (node (node (node (lf 11342520455) (lf 6420223629252828135454) (lf 11342520455) (lf 11342520455)) (node (lf 1107986125593821334) (lf 1343524) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761941) (lf 3162391)) (node (node (lf 10182981059645083369476) (lf 8264925065921484406828) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1614019) (lf 16443547845) (lf 3359067)) (node (node (lf 125905692598437) (lf 8265105214304626065460) (lf 125905692598437) (lf 125905692598437)) (lf 630859) (lf 1067481769849749676) (lf 13087522846)) (node (node (lf 130303739076749) (lf 127552476479496) (lf 130303739076749) (lf 130303739076749)) (lf 123159329734856) (lf 65427854778423) (lf 756691601501437968))))) (node (node (node (node (node (lf 286739) (lf 918821190502694928) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 91268860657676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16309199059) (lf 136905775308983)) (node (node (lf 900812293645844612) (lf 9150341752166807830558) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362526761) (lf 114360350015526) (lf 4362526761) (lf 4362526761)) (lf 15101305037) (lf 3440925)) (node (node (lf 14295408773) (lf 7527082324569524437036) (lf 14295408773) (lf 14295408773)) (lf 46734412161093) (lf 7047274567) (lf 3408225)) (node (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1053954476615417994) (lf 16040935654) (lf 1008898686447255592))) (node (node (node (lf 2483101701) (lf 1116987273641295888) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 90169483231246) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 134704470204565) (lf 16712114409)) (node (node (lf 42334217707533) (lf 95668115193886) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564851) (lf 130855172161606) (lf 1564851) (lf 1564851)) (lf 1585320401457348688) (lf 3162411)) (node (node (lf 14429642887) (lf 9150503889449974857772) (lf 14429642887) (lf 14429642887)) (lf 1630279) (lf 9076870068535266164902) (lf 3506545)) (node (node (lf 8486322024707362447522) (lf 7896161332227578953792) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 130306960662733) (lf 16577896691) (lf 11678277678))) (node (node (node (lf 7231862348606289805445) (lf 1008906378532012048) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7852171301) (lf 134149948997646) (lf 7852171301) (lf 7852171301)) (lf 122609976533143) (lf 16913268928)) (node (node (lf 3154255887) (lf 112160789856286) (lf 3154255887) (lf 3154255887)) (node (lf 16980123837) (lf 7674737355146901635140) (lf 16980123837) (lf 16980123837)) (lf 1990885) (lf 3473729)) (node (node (lf 156136825651220) (lf 8265006131814288850990) (lf 156136825651220) (lf 156136825651220)) (lf 57729259987013) (lf 1049465172316979368) (lf 3539325)) (node (node (lf 128104447402149) (lf 138552156323916) (lf 128104447402149) (lf 128104447402149)) (lf 12322920488879407054862) (lf 68727329169461) (lf 954870336271843392))) (node (node (node (lf 13355835527) (lf 1117004865827602448) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 114359276273686) (lf 1499191) (lf 1499191)) (lf 1827027) (lf 3383707)) (node (node (lf 1225023080250834952) (lf 105564391079976) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819226783) (lf 129756331606096) (lf 12819226783) (lf 12819226783)) (lf 7315693637) (lf 3490125)) (node (node (lf 352291) (lf 7527091336166825705524) (lf 352291) (lf 352291)) (lf 128106595147913) (lf 68726792233005) (lf 1335312)) (node (node (lf 8633859947400709554314) (lf 1114120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53331750395921) (lf 139104664330421) (lf 1117009266760155220)))) (node (node (node (node (lf 1204357) (lf 10603446288) (lf 1204357) (lf 1204357)) (node (lf 11142328842320922066958) (lf 127552744914956) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 16309182611) (lf 1117028513516142774)) (node (node (lf 11476770955) (lf 7084324430306089467934) (lf 11476770955) (lf 11476770955)) (node (lf 8120705077) (lf 135251071254566) (lf 8120705077) (lf 8120705077)) (lf 16980353229) (lf 3359007)) (node (node (lf 30238650327059) (lf 7084369473998944649260) (lf 30238650327059) (lf 30238650327059)) (lf 117111747322053) (lf 7986798631) (lf 3539297)) (node (node (lf 30239724216359) (lf 9150503894947532996662) (lf 30239724216359) (lf 30239724216359)) (lf 44535388872717) (lf 131407344877742) (lf 783720896249823267))) (node (node (node (lf 4630683653) (lf 819750793317302288) (lf 4630683653) (lf 4630683653)) (node (lf 7717969971) (lf 114358739402766) (lf 7717969971) (lf 7717969971)) (lf 1098995421161226388) (lf 1711436585662906428)) (node (node (lf 112711552835723) (lf 98966650126366) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362575925) (lf 129756331606096) (lf 4362575925) (lf 4362575925)) (lf 193520556818512) (lf 3359023)) (node (node (lf 118209782145171) (lf 117659287601196) (lf 118209782145171) (lf 118209782145171)) (lf 6912794631) (lf 8121032745) (lf 3195253)) (node (node (lf 1384489) (lf 9298167925027583557696) (lf 1384489) (lf 1384489)) (lf 130305886822541) (lf 16577880243) (lf 864790095440904244))) (node (node (node (lf 2617319431) (lf 900825483422728208) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 91269397528596) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568553951382) (lf 3187075)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564735) (lf 8707800059272789360708) (lf 1564735) (lf 1564735)) (lf 1990887) (lf 3178821)) (node (node (lf 1288081174635470870) (lf 112161863598126) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 57729259986953) (lf 16040960235) (lf 94560953065488)) (node (node (lf 127554691580068) (lf 123159530176596) (lf 127554691580068) (lf 127554691580068)) (lf 663629) (lf 136905641320629) (lf 13087801408))) (node (node (node (lf 7305658333200028598407) (lf 14227767312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617327796375) (lf 114359276273686) (lf 100617327796375) (lf 100617327796375)) (lf 1810525) (lf 3375377)) (node (node (lf 14161191059) (lf 116559507521576) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 129757942218856) (lf 1581247) (lf 1581247)) (lf 15906709733) (lf 3539279)) (node (node (lf 1466531) (lf 8265006135112823734324) (lf 1466531) (lf 1466531)) (lf 128107132035209) (lf 130307900154029) (lf 810737553727979550)) (node (node (lf 11068532865973856059428) (lf 107761266884616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 5436416017) (lf 9150688575524852891828) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 918826688060915728) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 9002947933666353479692) (lf 131403384971431) (lf 131403384971431)) (lf 64327135158293) (lf 1112522164304265398)) (node (node (lf 13624500363) (lf 7895981169550786134046) (lf 13624500363) (lf 13624500363)) (node (lf 1405189058732654632) (lf 129753513033766) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 794719) (lf 3490079)) (node (node (lf 10256777044238822162438) (lf 7527136367765052981292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 117111478853765) (lf 15638257863) (lf 3342691)) (node (node (lf 96218610196615) (lf 9298167919530025418806) (lf 96218610196615) (lf 96218610196615)) (lf 100344237589254090412032012) (lf 7315726417) (lf 918841537910636588))) (node (node (node (lf 11074084997) (lf 11677319184) (lf 11074084997) (lf 11074084997)) (node (lf 16308936883) (lf 135249460641806) (lf 16308936883) (lf 16308936883)) (lf 65426780905495) (lf 16980549821)) (node (node (lf 112161729912970) (lf 100066161770526) (lf 112161729912970) (lf 112161729912970)) (node (lf 4094074925) (lf 1949806) (lf 4094074925) (lf 4094074925)) (lf 1843423) (lf 3178809)) (node (node (lf 7896026205551422750854) (lf 136350985551916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 127008023044231) (lf 136904835915945) (lf 3187075)) (node (node (lf 2751782921) (lf 112163608428616) (lf 2751782921) (lf 2751782921)) (lf 8707854109071898132620) (lf 68727597867123) (lf 1116991674574110772))) (node (node (node (lf 4764917767) (lf 1135012667535654928) (lf 4764917767) (lf 4764917767)) (node (lf 134702859460773) (lf 114359142055956) (lf 134702859460773) (lf 134702859460773)) (lf 761939) (lf 3293443)) (node (node (lf 95668115988618) (lf 136350046027806) (lf 95668115988618) (lf 95668115988618)) (node (lf 4228309039) (lf 114362497499206) (lf 4228309039) (lf 4228309039)) (lf 1925315) (lf 3342661)) (node (node (lf 14966579343) (lf 116559910174766) (lf 14966579343) (lf 14966579343)) (lf 57729796874249) (lf 1071986469458493610) (lf 109964249595920)) (node (node (lf 3154485291) (lf 136354475212896) (lf 3154485291) (lf 3154485291)) (lf 5436416017) (lf 139104933028069) (lf 954875284275494988))) (node (node (node (lf 40134926016521) (lf 1135043453861691408) (lf 40134926016521) (lf 40134926016521)) (node (lf 855784546461073558) (lf 134150485868566) (lf 855784546461073558) (lf 855784546461073558)) (lf 794717) (lf 3178773)) (node (node (lf 5704425491) (lf 6641611587432091074604) (lf 5704425491) (lf 5704425491)) (node (lf 581699) (lf 130857722298476) (lf 581699) (lf 581699)) (lf 16443613413) (lf 3539285)) (node (node (lf 88255274414894044026257412) (lf 9150503893848021368884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1044949476249747592) (lf 139104127393965) (lf 10603487262)) (node (node (lf 95119232770189) (lf 8560226073697495678984) (lf 95119232770189) (lf 95119232770189)) (lf 14027423944) (lf 66528440377431) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 810742494416699408) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 81373390077966) (lf 131404458745999) (lf 131404458745999)) (lf 134704470319301) (lf 8121131113)) (node (node (lf 3020005387) (lf 94568603549726) (lf 3020005387) (lf 3020005387)) (node (lf 1414164371881738282) (lf 129755526299716) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 778271) (lf 3309861)) (node (node (lf 10671546503) (lf 9298023798844391161900) (lf 10671546503) (lf 10671546503)) (lf 7822338331541218279556) (lf 16040911015) (lf 3285391)) (node (node (lf 100617059360903) (lf 109964048269376) (lf 100617059360903) (lf 100617059360903)) (lf 112713566560397) (lf 202317388120144) (lf 11544059948))) (node (node (node (lf 13221601413) (lf 1135006070465789968) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 8781587005880947834894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804116164807) (lf 16980582593)) (node (node (lf 17043571204103) (lf 9150485867354883948574) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389107757) (lf 130857453863016) (lf 8389107757) (lf 8389107757)) (lf 843811) (lf 3522875)) (node (node (lf 1220745) (lf 8264961095818015064110) (lf 1220745) (lf 1220745)) (lf 8486466154191170060422) (lf 128108474212521) (lf 3416479)) (node (node (lf 7046766629) (lf 8265105227498765598796) (lf 7046766629) (lf 7046766629)) (lf 5436399631) (lf 68727597867093) (lf 864791194952532022))) (node (node (node (lf 11208302727) (lf 1135017065582231568) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574676) (lf 134150351650836) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1558297154291384394) (lf 3449251)) (node (node (lf 44531361898505) (lf 9297942731852075089960) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575599) (lf 129755660517446) (lf 12953575599) (lf 12953575599)) (lf 8929278100447367282850) (lf 3457353)) (node (node (lf 1843393) (lf 123156980039726) (lf 1843393) (lf 1843393)) (lf 128106595147973) (lf 7315693613) (lf 136352529055760)) (node (node (lf 15772000427) (lf 78074452492296) (lf 15772000427) (lf 15772000427)) (lf 53331750395977) (lf 136905641205941) (lf 1135019269370642508))) (node (node (node (lf 13490004103) (lf 6641584558137745408030) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974220062870) (lf 127554355527716) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 8389369933) (lf 3211543)) (node (node (lf 12147925139) (lf 9150368781461153497132) (lf 12147925139) (lf 12147925139)) (lf 1630403) (lf 16443547813) (lf 3391835)) (node (node (lf 99517145063557) (lf 117659824472116) (lf 99517145063557) (lf 99517145063557)) (lf 876619) (lf 1957999) (lf 774711505823563816)) (node (node (lf 846771849111306380) (lf 78074720927756) (lf 846771849111306380) (lf 846771849111306380)) (lf 1728595) (lf 136905775538391) (lf 774706000279355408))))))
set_option maxRecDepth 524288 in
private def p20521 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143a35dc7490d760a7a5ecc51717b12fce2d3860c97e3092420c80fc867b0bfc28b8367067925ce0b58972970b181c13e443382d62e12217c42f08c610ca5f7c2c503fd2fb6303845086470bf41914beb88d611a42254be9855608825f3c1170d9e19f639b867c875b0bf401f83ac97cb14642a2450f82ca143a5f1c0e9022d0eb61d78320873f0eb41cf846c97b313cc5ec4be1887e11b25efc03b01692f7631a864484e309c413a82ac8e270d7c2a346d58e721c4c26041ab82d606aa32cc6590da92f6e04680d49763131c2a2450f8a1e2ec25ecc35f0a852e9e5d3857897af169c31a85e897ab078c1564bd382ca14440c84bd1808605025a6c2690c3e09243508b4c979f11a41d8458f89aa163a5e6c57b174f13542f4445385fe0d845d3445188a2119c2294b6980da2da25e5c405089d1c6e2d384fd09bd14ce29981168b170bf42c5466b80762eda299c6810db509fe29980510e3601ec381866a84fb09f4153827e89cb058c2724bc98bd208dc2f64b4d82ca142402a819086730bfc19c471f82ca03a41348191022e1a8e35186818e3e1a02132c0670679098613282a304c125ce0368b4c9217048c251844e90fb21f44b982bf120921f615a82af0562242a2f9c0c5018e21f22f6c5f3098e17b25e3c3f3090e0eea356c7250d5914ce2838532978b14040c54bc3884211b25e0c08d01652efe2d385ea977b0b8c13b4bbb97762b9251fc3dd018e161451f4bbb8c3e2baa30ac08d01a1184630884cf0c292ac65578ab10b222ab20d6c16b0a4606b2349c2df0d252ee617e8485090e0c9235fc29f0d9a1afa5dbc08d0169101e20385b28e5f1ce43974bb5811a034a5c6cb8d15652ece0b681dd00492ec61358190975f006426f4af98c3e2be2398c71f0e612eb611982ac975705ac28f84de9753016c5d04b7d802e2df239ac1db04411bd639a86f4974f00e419145ad89be16b42364ba58a261512316c4750c590c2617a83089747144c2a146b78b5211b2272c24509ca00b40ba46a1852a1a8439b86b69743076c04980d0973f0df423983968173128c0ac40b7816e003405c4b93972612aa5cec48b061e0eca5cdc2db01960542282c2d30a092e662f185d109bd2e5e15f85670c612e562568b9385da1c2c38686c88d27076c113465f891a176431d443d887a197c3494b9180860c7a5c7c01d002e128c06946538cd2194600486530ca10d0603582ff089214841a04b8d8c3a2aea5c5c4f306392e2627a81c70a8d013613d844f04661014085400180020134534442384b2042a20fc41f084611b25c3c4a502c12e1628c81aa800300040288aa496fb00740694b7b84760ab25bac5e10c512bb6333814c953b08cc13c40018002013c5444505856a0bb21d3cae50c3a2bb203ac69b0d71012e16582cd0315000600080e11555012617f8129068100060258a310a4a0bfc024815316fa2dcc5b88341043a0d74223844100022a8423684b916f60e9c54e407385d60582000c0490a4a0bfc1a08b7d043a054c224844700922dec039807500962dd425c8ab3156e141455d861d00020e241fc4b8385fa05a4022802497031014236425784a2095c15646798e7219e2399c2c302c1196632c8732953f14040228320874f164454f83a707f12dfe03881408d371ce434d4b7d82a6035a5bdc36316f3145c5b84b7781da0ab25bac441009211b45188b73812a034a19dc2ff06752dc617f833c96df1474292822296d30bfc5b44b6d82f600925b2c51d0b0d1a3e5b2868e8ccf199c3474b6b8a9e161a5b4c52506792d9e0b581ac96cb1d243824b638202041c0124b6189aa17aa5afc48b08551bae24b8477078a199c3754b5d85fe0d025adc6fb09592d6617f852506812d5e0b5852503592d5624383f307652d4e3a486ea8da71b4c33dc71f0cf52d462d385e8969f121c1d946d18e721b425a6c52503551be63a486f88ddb193c38346618cc21bb2355c73f0d55199e333870509591bee39e87068cbf197c37d4b4b82b6231a38cc48f07711ad61628b348d0f15642cf46858a820de232ec6b50e6a1a1a271c707000b197434281468003001400084e3061214cc36887390e312d262e082bb0c5d2d1e0ed8222968b14542a14b4383b615d40be82008a97130c30745498a92130c2a54b41899e13542c34b3f898613142c34b3d8cc61d1259dc09b0ab22cd259cc51b0c1d1c8e3308722963b0af458e4b3782da05bc1564b3583b60812599c38308d92cc616685770c752cbe297859c965b016c043800d01a52cae03180d29653198433980e28d4f1b14327c73f0d09076632786a703b12c9e0bc82c903fd2c96180830308d92c8e200843c964303cc2da842c963f158c0f94b1d8906158c3184b1b84662c62588c0c5093e2c4258cc1db05920ab258bc483028d1b2e39e86c48b1b120c317458b89fa0c8a06cc58b099a163206bc0d7002a0362332c6650d951ace33286b28e23193c38884c0962b0b7c32246af8e921aba589c40508591c862cd86310e421cf639f873c96230b541768b0f82a22c363618b0b8e921a3a34bc70d0d2d2c261648200960f0b4c345c2b305da028c36481490cc7198c3454b0581460524581c0e316031a1439f8670924f2c0449380a5104d2c0605180ab10cd2bfe1ec8afd892e12b257dc4770566051a258c381076112be2588455095d) (ReplayFast.packedGroup 6 0x2940a44d0d873a0eac23640ed81da315a609c0431825315602f852318a9342e2a78b64974f13dc5d34d09894a191a683c13d089d2ebe00d8bae9a0b144c5b54d038af202c42bd4c3d89da30f25adcb5b0c6134061d18a9e8cb300f468045cb8cb2172a680c4fb03fa061a211c42708451c4e28b87129077207c055883a99ff120c16086308cdb01b43364cfd890618c233dc67b01f933ee288871e99f304a4303827a99ef04a40a04b6196c215ea03cc66900f133d628d8b6a99e7153c5d54cc189323302678c52500da3152677c0ab029133b60ca81d099d704240a04ce98946181c099844e99cf15542364ce5880a10aa671c1e1044d338617e83010761337e239839899bb174c2f284de99b712544d64cd9899e130c2f74cd788ee32fa66ac477197e334e37684aa99a30f6c24b8ccf88ee333665f8ccb8dda12b2664c0c507b60544663c68f095d19d633a870e998b0ccc1b84cc388d611a42274cc182a207d634784aa83e307d414d81f0997f0af4051814895b30fec1da4acd959a27dc1a48ad8997b15441c34bc99792096a65dc4ff031508a60cd81cc844b08a415482249973065413e4c09832a30241114cb782e207b265ac523034d32ce20680f0996301940d246b384221acc1e34c7f81e631fa358c47f0c611a5e10886970d6132be3578210995b075c0f94b9788fe2e5a1ccc37d073132ae0cf8bbc995316d42c64ca78e8e31c22c7c27704f204a42c74ca58576171c3174ca38a32150a650c23304bd327e23483b6993b0c141d94c9b89f20c8a64cc6cb0c6131ae23583b6872b31ac1ca4c97821210b264ac4fd0641324e20480f0992306cc54546f78d1a1bda647c1ff191b13ec0c44c8b8a5e167a316c6fb0c59322616084830ab218c2643c1791906321631a8200990705e412e4c81880a113263fc5b504bd31f61be83c698f701940124c798ab2081263bc2ab040131d6202842898e711ec2df862e98e316fc2c6465d85be089a126c65d04990e5e372839698df14640d346b38d661bba372c6e50d1131b62908c0098d71b043a2471b8852010c38d4c6989aa15e2633c19504413196035833a98c719cc34a433f86ce0cfa389c4f30e2501d60ba824700e92fe62f785e904662fe2630c0ed047d30860328c2098bf189c2a24c5d80ce2ffa3a4c4190e91095e006809304ae062260fc065183d316e01e8186989b14046264c59838e062262bc5ab047d315628080451851096602084ff04b20622629c44716b9314628080450649313e26a84c50bdd31360228322989707dc1564c2b838e30aa61fc4f3187d05d61238174989313c4313854296f301ac5bc4c4789da0c220bac4eb02e93116084825e98870e042ab4295846609ea03ac075052931060348c2a987f0d7c190466d8a4a06a2056c64d0cda02b261ec02f048a05d261dc4ff031130e611982e304f530de230844e986b0b2459a4c3382122c4a618c11d01e130be0e5803700be30aa616c4f5030d30ae28c84f5185306ac0d481891636061a613c501031130962808186867b018419e4c2380c22de21ddc4bd07f50ed61da84650775308610e851f16cd307e10e870c983b0b9413d4c1b895619543834c198466096a60bc523035130560f184de9827109c1924c11811e079a607cb3f174930362778544981713c428a86230a892f5e28e8b5c973f12142154b1f8b4e18845fd4b05890e0ec2081c10301e11d26274830a8e7f024405a47378a2a188c5f9472d89161cae215846b07651ca6030833a867f018419f47258706026238dc4f906411c5e59f8ba28e2b29fc0dc8a788e1b147c0d4467b8cf6002219fc517067d1c2e23b84aa84ff0d3c13f4703857a2c122c7c51b0b1d143e15f8b1e809f013c287430d85fa1c6a17ac3cd173d05de0b1817682eb058c0ba419385ea0c320b2c16503250cc617b83308d9b18845eb468d8d9a1a3233ac6cd0ce91b9e386870a8d831c34373465b8d82196a32bc7030cad1b9639286e48dbf1c9436f46738e4a19ca37fc73f0dfd195639f8654853f1cfc14f46e38e7e1b8a380c7490e011af63a486bc8c9b1cdc32645a58e5a1692380c7290b491bfe39585a489831c5c26046fd8e2a130222fc70108bd1af637e845e8cab1bfc22f429f8d7a0a7a004c6550011193632680088caf195c004465b8cb600225e6c63509ee2f3219cc51d06712f4e02c8bd284cb0bfc1324bc582d22f125cdc49f173513960df84e497230bf45c8404b82d2012a5c5c2fd17152e2628c8b8883cf05b40f341a982d606a20d3c16b034d0e1e1808386831705a40c5418982d206220c3c169030d06960b581a4863f0bf418f432585fa0c9219fc2ff067d08fe0b7823e88230c0c208458d85821632190c2fd06410c7617e831c96af01b45ab4a9f85fa2a7a598c48f1661302615582a904f1301e202844a980b046401242098c921764323420384060a941044c0386c22dc2600c06116e12ffe28e8b70875b13e41d64b1b85c62c6a352c6c10d492ff61c183b697f7146c3064b4d83722d325e1c7070de71cfc37940ef81de11b22c7c58f0c1910962128bc286170bd4185419182ca06425fcc2cb05592f5e27b8bd697ef019c5ae4b5980da2d625f0c44517c11c7e02a871e97eb122c2164739884a0502287c2490c36143a38ec7390e39172e27484190b95143e0db826b0d42)) (q (ReplayFast.packedGroup 6 0x8cc13b48858136378a319c2c1090636ba0d3c7470c65069668989b113b22c1c442815b034903864ef89ff01c228ba0d2cda9034a08cc0d3827b11e6148c0d48065003605ac4728db10a8a0b246f648e584660b246d68de0834f08cc16480690272046c0d4825b09a2060c5d982ac834b069c65a81a5196214640348db111ca17cc512826d146d36c66ab89ea9b53354402f82331bcd36564ef89db01ba27926b9c5e904b927ae4ef81c3146522164428179039a27ac0e74b0782f20b241608b0703b2096c2da80f30b1a2cf458b4b0789060b041558d15164e15646d849eb960e05e4164807d010a04fc12d826102de0aac11a8d150c4e13c4593854309a213346b9488592be37ac4ec815b046609dc09e82790592049409c81290236096c12f8b1f110a1dc60c28d9513d628a46d480c30ee127ae0db89df041a27aa6cac25701a122166ca88849af708cc16486211af537ae6f5895e9be3120c16082c90d061cec58b8c47195218c4079809b04be1564155820497432e8430a82049bd723cc6f58a889bdf056c06b4b0782f20b2401a8033160d37b60c284f104b937861198de0994f0b0458b868d194d37ae0c789989bd3093c1564de78352148c09e827a9bcb03cc0a04de38cc6311a6f0cc0519bd377e68989b09bbb06142a24da985920ab46d481051765373e28c8222982f017c60b4db580be06aa6b9c025015e15e2506ca0d13ce036c5184d1385d611ba583cb270556096a23fc47f072218c24ddccb516ae06940348450927f0ad4317492b8bc2363a2efc5e102120982237c6491b9e11bc49a82b10596176c05185df0d8a24fc4cc823304be097449581710d121ab40f6829d05d924fe2ed89350bbe1b141588d728bbf028c15882cb0c9e1aac4dd892b1a2511be324846f1b9e177c58d89988bbf176c59889c3056636d4687446f8c9236cc237823313b2176c1658d1f04be03cc4af89cf05660b4c23e8d91028d11be49f86491b9e176c165895f0bbe24d40eb80a305660bb458386c508de1aac31d855903e5177e15985db166223744e141818bbe06041304dd987ba37626edc3e9137d37666a680c51651375e235844c9a831a446a048dd9b22343a442c88511b937561ee87029ba705fc1304dd18ae218ea495c0f30212051c0a1847d014624aa6e7cdb313b1373604d82069377123c24689ba9a2718ec13085591a25372e2f38d2a960702945814dc987ba038a6e3c1951a2d26ee15989bb1a1e346c4924dc58566343a6e1c2d51a99226669388989b830ad45884dbf824e0cd42284dbd8d8636ee5858d4c9b73118c23583b88233042411a81189b6f05c41304db585a236426d9c62b0c8d36c604d8daf8c622cf46234c9f88c2327a6d6c1df0559301616481850bbe097208fc11f180936ae02d80869b530b24156825b03062eca6d3c1850bbe0982594cb290d29369669888fc8233046464943d787ae0ca41e248f1961a053a442c8851a8223c26d1c2db02a1368611a8b189b37120c1608d9b028d35f60678d7c9b3f060c08282609acf031424f8d669a83030c16d8d409b3b019406a4d9b967a16326ccc6ad0d11365e32782c91a85365663f86909b2701a40d44d918d4e0bb26a7c48b1a9d363e1308c25085d363608681409b170b24155824f03fd36262458b249b0f349c47e4d439a860aac63f4d439a8608126c2c23318fd360e15582a5182936061ee80e49aff0aac152825c9afb03340124d7b8272097a6bcc3771aef0e8c1ba422b819e065c1154749846e16ca2e5c5cb0e9135d612e825f0082061a6b9c2d105d935c63188d6f9a7a1d1a6b6c235004935ae1648b19166e08dc26f4d6989160c3c69b84288d2f2e6c16d86969acf34c416c8683161605422b3c2bf08fe159c31887450cc633ba6b2c2ad03aa07ca6b1c2231aba089a0f3c3810706079a60acb37182a0ab26b0c03d178124fe169893e9abf30941ba4d5d80ca06aa49fc2d1127d356e5d784df00420352692c237055926ee68789ba8c27131c261861284c734941314d59855a2cdc0ef84de9aaf031c06288a09aab00fc19243a987520fe26a9c37906e201845ae4d5180be06926a7c30f07613536062849f02a1352e0ca808503a135261e883989a8f077c6214d458b1a03cc2da842e9a87026c6234d41893a054269fc2d502a134f633282ec9a770b941564d39822612740a74d3788d60ec2358c5610d6134d61878d33821210ba698c483197d34be119812104f534b60ed8b089a570c3c2174d29926a349e58e8483167a32fa692c2ab040d344e0b881f099bf180430284de983b08cc60e4cc982f2074a62ac1c518a9310624b8cc8838f071c6204b23892a2c8a114c07d0451320e1e68cde83b30b24641416782ce0762652c2bd19dd311e1608d12806300c46234c5988f632923a4c02f0e912be627a8c588c3b187457c40ed84a603b2609c4fd182530960228c24978b01145e24d2388e634861f284ac99df120467743ad953e0eb40ff4c7f8582120c327873d028e31fc2c64d1f859604242f3825e9a3b06545de4d1b88fa32fa687c4811a1d19ee24a870a887b10f40a7408b811600a433d4c6785c6319a22fc37d08f2117a68cc46108ce325e2f08c969a2f048417282769a2b0aac1518179040131ee1118227011a31ea63bc2c918ee0972689c483029134461f480e29a1f) (q (ReplayFast.packedGroup 6 0x10145e5860b08da0e045cc48dd85662372702c5d91661375658b858d01e63752701c64f184d31666138b3d18b138060bd808103a537fe15c82ec9bfb05a40b581ce9bf7283c36243d186fa0f441e34df98b0a257a6fbc17b0162080a6fac033016937ce11c827a9be3128c5e54ded85a226626f5c0850281379e1a183fa9bc70a944d74dbb839e36ec0e84de189fe00f40c54ddf8b4e183a6a4c4811a913666019814099df002c06a4c8785ca321a656ccad1b3233ba6eec5a719b2183a121c24303d937562da8b129ba7088c1558d1c941f0b045074dc9847234726ddc037197536de07a80f90cb52d8627b8b609b6309bc1104daf967e06226d4c03d09ea06226d2c23b0b9a101a109c09b018a3722107c213053a083a6b2c60702522e1433684509a7300dc0a04d1f8496163265bcb3b0d2235ea613c2b908fa03ec0a34baf8a3218a259dc2c10906193c39e8b3a975732d459e86b0971b0b6469c4b3b988e2cec3184b01808a309a507c64f0e7a2c5c124858c8bbb177426f41a78136120c16081a7188d276e1028201007a30ea4a8c01f002202d2356c30305fa10a2287c5db091e08420f7c2b103dd029e0538dde84230b2c287863a81b728f450a80db13e9010612f804104b907c601a81cc8263163c5d540a784220b7c09882cb014e32dc1198d1d032a04f409c812904f233b439b825e830b008400980b2814f084416f8131059606145808cb70466347c5d78951126a2e344e782bd1a361a2435680a70ab23592053c185171a23cc09882cb014e123c31d85e5141e276a053c935139e346c34486ad171a029c4e18565037a07c24a8c23312a2041409c80b3177a09ec0f08270996f06140ad8cb6941f06dc0e18a0717ca283a694c2cb0bce123431d4cb791a626645c68910975f04fc4684b018c7e04c2053c935139e270c68d8b01014d273624583b908d610c2468c997006e096a018c34300611f6e2678544826334a43ed815b1a521f6c69488d11a5204c41618185126608cc5d782bd018a0f7438180e308fa19bc33889cd16161aac0848d4d04b60a7465b4d29830a34a2053c3e9014e039a237c33306ed04c6098846e9b2b13d427882609b0f10146bfc30f16bd359e0b6816b044526be113822300ca2ed24cbc25b0d76061a48dc05b176911be23781851236349c4d7413182b604c244cc40509160c3c2144131830a22640988997175e244606283dd165235ea098c185122235fc6b38898825704c409580249b0335d403482209af70b646a64d75844e088428f81aa9703122c5c040e19b2a038406d80df141534ee3278cbe98b71034236495d85620bb23edc46f135d1f663ec87db0049254635d8c5b04b51aee12d84ff04bd1aa61198d3a8a1f097427d8d748423143c165821112be35fc15e80a303ae1aa44ae822d0466254435d41f39b3207ca4a3c1051ba51aa615e86830d52050c4a381ec92bb0af412e825f02e203cc4ae49a98a322d9a4aecd7b0285251e0798db691fb00fc5e0450f830a143c6c3895c8423084447e8d8108de251c2f389a908fa031c6ea4d81830a11bc48d4d5789160ec2643c4a302660562108c15b0421254616b89988423084447e46978b0a1a5a108cd7f12a2179c64388d30186075c15e80a3139e11f468d87030d061a2435786ad0422164c0f949519afe179c4a880a31a361a243398d571b9135fe0c289348cef148c30740fd8cee03f247ec1850b6a143c47e46538ca601ea287c18513b224d40eb80a31a621a24356850e9af736640f649119a4e2442655c13904b532460df8a8a91fb257447e8da509060b042b181a78d1a069a44cc89911a1321e16d88d2975f028c4994b8d814624d224ec5fb080210f624e843c93d7076c1004771818e038a0e0cb0101cd06d60da8a7f192227a20dac1b50376070453c474980b6017c110424f824a32aa0d4c2ab04a208020c2cddf030a0b240d48179049e0b7c0ed8c87164e080411b85730aee18d4130866b17be089c110802119e5093e1648185035205e43b887490466076412d8c870ba617940b681df027223940ce824e8e9306140d4817913d615dc31a8d7f04c21d2459349eb82f20b2468a820118ee096c0ef85d30bca04fc0e681d30a322ebc5b3477185920a9c1548c868e931d2409f81cc836b27840da89e28b1f134426b8586835323cc0d48b1b030a18fc4eb828b133106a60ad88d311e635ec0c282c90c7e0bbc4cc823312be1fbc3f989d70186163c6d48b8d03523604032825d1bba27aa2c7c233059223942c78139027a049408d825b0ee2097a5c6c5230a322e326c0c2c91b5a33726bdc8f31af636025d8c5151762183a6c0c28b13ad35ee31f81849a2702940a24cb58582343a658c25b160f28dc3468747195128de07989ff85822c5a0c2cd13030a26c23a4cbdf002a2d9c09f851903a5173e20585ff0b9e1d224efc6270c850616177818484af04f422841859a2606144d841a5818a36020c2c9d9160e190c0d28b1b0309093e3f984de830b069416489df03b6095c113851f0356006c034805f030a2d0467982010282093c60a425793be0694164815b03b601946ae84c30a4614645da81ff01a6095c31449f1868e27c24efc15b13b2277c3214185801600541648185040207fc2ba80b493bf277c11982791af623924efc8d313320b646dd8df091cb) (ReplayFast.packedGroup 6 0x120c230845b095a1c1c39e8cff0ab2193c623809b07721f541cac3950fad116e72182fd06061ed462c87e51d821ab2218c431034e390c3f68483188e193c51b4431834e390c3f682c109060bf4218875f092e12b4383864f0e7a27fc2c68c7301e616d4217875a872b0b042418ead0d62158422d839489b316fc25344318136390c3f684d9014a028c21844d9834e120c2ac8cff0e8a1b9c57e4431834e390c3f684830c56137426b84d10992136417e84310fba122c2f4864b16921e6c57f87071d42356c3d28589018e161451c4b4989062bf416084830e0e1c24327873d0e4627fc6398b4901e61e643d98ea104c61e8c3c28585165d1f760d38e430fda10c431582fd092212bc3ea870688630c0417e83b90fba10c40798ca713fe1f5c34687470b1a16d435644318862338670f874488630b0417e83030b1a31cc2da84310fad28de3838afc8fdb1fb4241862b0992136417e875d0f6a029c62c8b490bd61f943a2842f0cc628da23fc3f308fd1d66042854488ff121c67041a7879611fc3ac8ce1090e1ed462c81a70fc91d661e787589d2f2eac3ae47b58eba029c3da475987ba1d62721c4b709762c9223fc3cb05fa125c74b87070c9e1cf423f8c4719fe026c2ac83b51c853a5e24184aa9c870fc43ac447f8582193c39e847f188d35161ed83cd0eb11f56327873d1a8a27fa3e9c4a31c851d5e74b87d50eae0f6c74b87d5095e3a5c17e87070c9e1cf44ff858d01e616d421787d308320fec5654ec39d8210a259ecb3d19fd1066327873d13fe10642c64d5785fa0c0c2428d571d832c1c2154e979d2e1f4424384bd19c13afe0798d9a9d2f2eac3ab4d5785fa0c0c74b4ce186020bf467083b30ab22aee04d8632834f0c0417e8303091610a46ab83b30b6a15640d341938832064a21bcabb086e29a22a9c54f0aa6089a75ec4c3099a15f2622c5e718893aee15f856308ea18c2015c4e7005532562158c950859238e30f88e29d73187c03a4eb3837e2ab240cc0a7103100ae0158eb29d6f146413c48819026031444042b785fe0ada75ac4e104fd108e02284229d670e4c1844eb180be00dc0e280869d5f13f47464ead87ca15845ad4eab8c462efa6d8c2ab1b613a961f880c31d493aa616a849917293a9e15f856316b53a9624c84751c793a8e24c8b5a9d430b1459d4bd38d921b9c38546a18d422f4a74fc4a507f13a766c88afa9d37193c74cc70715fd3a5e242842888cb11ac23284289d2b12846404e93891610a242dc3eb07e2216a748c4771d1f332c0a24e8d890a2c4a131c2c902f2098a253c483094e1bec2c64c458466311264cc2b50ac632644ae4e8b8bb639a2744c56b18853a1e2b885e30c753a1624a84aa9d07032c34b4e138572051a689c4811a2508ae173822a9b9704246e54d67847a384a63dcd6718f52d6e23a8b5a9d030b4c16889449cb7396c6aa8e7f93de0d444fe4e7d857e18ba73dc2bd029139e60948bec925704244954c3189322222543c0ff186106ce4f281b3150d39de24c8495119d39d624c880e9b47030c6d14e73802a002c0594e479c8e12b2443c3af110d39c60f285569cdf2acc0e189e69cbb396c4f78e5d13f939b62358465085939ae15e81469cd30b2c31d4e5f82d2397a6b1c2ab0466358a081c4090205101e11b84069ccf0d545654e6588ee1c0a731c2c90306367c0d4825a9cc30acc0a44e5b9cb62b441a48adc9cbf05b41004e5d868e27ca72dc34f06aa2b22618c40d186123a609488e487bf0f7c474881497232a7c18e8b9109fa098272cc4f109ea0972586cb0d12b9395e4d280a510b1395616e82df16ad06a616481a89ca70b2c66e863a9ca329f454481b313cd393e24783b09c9705a47254aed89322bb2081c235020530c611a8c3083eb12640fa814c9c9b0b5417644078baa101a6acc2c91ab1392e0b581cc9aab2b5c572834f13e922c627c831c910f13e46aa4883910622c44438289110139260308037010d391e347814e9c8b12640fa814e902f054c0a043df87da0f7c40b4a8b89fa17a24f1ce451516070c4f14e45836e06e44f44e43824611326b6cb371ada0ab2720c4cf098617a26b9c16902de35ca6b7c06300b6050249fc2b51ade24fa71fc179039935ce26d84cb1ae538f625688b38d1e0542458c293050e22ca441c88311720a2c4584e3b951209a453448e987ce23a270fc6e7095d10e624a84388bbb005c005810a8b9b17342ee46a7994a1a9c4ae4cad815615946564cfd8582193c39e8c4719fa026c70f4e39824a067c13e4e3780d22d9a677c00d19dd38d627d81891c67003400580d29c63007400b80d08b5b2c942d64e2f847e0ab2708c1cf1c2207326e4c5af047d1a8e08d8dc882cb1a8c0b24e2d834209f2715c2b50c6138a62ff840b08950ade29085ac853f075c15b829e96230acc5884e1b82f6386a713c2cd0559347e2ac85b517ea11ac7104b179a3e2c5a710c48b077238841db4e2589fa2fe22c1c5830a5714ac2ce40478636011a711c12104f9388618783fa9c3f156410145ab8b5617aa70ec4f707712eae1608baa9c3702c40ff424d81e609340a14e19859a15dc4ed8b309c2f08ec13c4e15832a0b8c5a34e13881e16ca708c0850a85383e11f85af0c5138362d586289c1708f41564e09803a003c05a4c7985660bb20eac1d518f1381e090848f0946)))) (q (q (ReplayFast.packedGroup 6 0x842a789e303b607fc0c184fb164e094c2bc83210c82396c40c804f10290f7e16181db05be3494129866b1ade0e3a027c3df009e029447647e5897a0fe46bb83fa8cd71a4c032802084a7076c16182df04a6362c156425385be076c16182531bd22c22129cb1b05be076c12984c30aea19ac11087e50fc606aa3f2c25309de04fc66444c9899206fc0e189e084a70b7c58c825303b60b0c692803b1b421d6c2a7876b0262146c289832f176e1a0e2bb86290d051f8e00a800b01691f7e20b8a9f0bbd1f760e28db48fb3042474643d187a2343a3ebc3290791078e0f18e888fab13c45a847d18cea0392096c40d025a113a3e7c4991b451f1e05181f319ad1f1615a8d70895310042548bc308390e3e0ed8221166a0e3c0ff47c18c9e1cf46ea47bd8c9e1cf44ff8b210c5d137623e80fb09b907e60fc81fb05591ed628a85af09bd09b61368269151d09ae535826b14c51ece041807f00491ea61308c2513991e962a7851d09bd1e8e15a8e4c8f4311c4255408b93fe022c623479d8942301a3cdc03f110e0c943ccc4fd0c751e5e2a88091070d004e0098d588f2b004c729478d802635b22e6c0130b9904ae009812a8f0b004c703411f8026047a3bec0131af91dae0098d6a8ebf004c60a475d8026360a3adc01318f51d660098cf28eaf004c66f474b80262d8a39ac01319b91cc60098bb28e2b004c5cc44df8026137a012c01300491c465b884cd070d0ef61de8a45077e2b821dec3bd078228ea37bc06118050f0e01b83c28daf00ec5e046ad80720c7a284c5090e3d1a0e0af864288330f6c57e439385aa0acc23b8d9102910e460098205040202345b642a585560a9412d438f802613ec67943558b4e385a027ca0113ba285c50c804f14110c0e1818355142a0e34508435587220e4c565430395ce28741c78ad2803711dc26b40138ed6006c009877d05aa390c3f984190d59004e34180130ff6006c23b835515fe1c1c3278afb01e60c0a356c01b0d3b0acc23b866387b62e521aac15d06a9135e255870f0cca31e21aac7f300261fec26b82ff0e0e1c3c327866508ee006c1aa8afb0596176c079825f04c208cc3e282d1050e1e340bc895d0f41006e00d87ce8bd317d4591458f88ea17a226bc01b0c91008e1f884ae8037056c0af87f3083211dc1ec801a80430b7c5a3401b895a1c1458580230b1e006c01080d30d261ea45cd877c899329fc0de89e8872f34ec383402382be1fcc01183cb02b61dac23b87a10efa126466642fd8e2a06c4648418588ee12b2011c18502be1fcc17e866300462abc26b84c90af9008e17e80230f2a15943e842fd89ae13242be869d05fa0e5c57342fd8c7e0bf234ec15f1a8a1fca0d9c1b315051a0e72187f28cc70f341e987d086ab0d543f54397872e1e742b287de8af7332c65244d1857a32b217fc47715fd0bf617f82fd09a10c065948150830b135c264830105fa06141d983b5091e15ea268c37309a2132417f82fd0eb20dc2325c2d518f117a615a8b928b7b11dc2de45cb9996309a2dec2b31d510f961f2885a8b470d3c4f6458985a60bb2295c0c71cc913ae1728d2e89bb309c37b841c87330f3c1cc44b98586328225ac5db09670b2c12f430385fa0c0c23fc48d0855116e0bc8260886f02ec0a6443187e212b21e8c3d116a61a0a20cc4990ef9105e2f08d328787072c0c443978ac2158c3cb4395886e2a921c5c4a108990cbe16f873480470bf4197838b0686008c1fd438b95560d1454d417595360d245524027804e05d427582470d3a1cc42e443558f7a03ec709402386020c0c01141a789320b6472340139c86004a011c4b9096a11b2009c1a70026008c1a2832f85fe2a92011c02315550bce1aa89f0834f0bf454d4167967a27fa015c2db1d49008e6f380138056008c00987e518b21ed2060c4150d79004e25d801300421d5c23f80b5034e03040b387e3072a120c1c9838b19fe1cec3a2866313fe105435e8493164903063ab847f004603043eb416786020c0c23684b3142903065d5875a8047355c060802b0916008a060c2fd06063b0a015c1a709062bf41cb87e3072a069c17982fd0e0a1c1c384870f0d5e2d4c327873d083219cc39189ff188e163467f80f3013600ac2da84e90ab21b3c36b89cd0e961d6c693855b013a125c3cc83c3018216f42d187b304c61e140b380c70b0a083c07281bb0b39059e3cc82c10f46059c7508b1b0d7e1f1c16887c0818313a42e587111b6e1604060832f07910f0e3a582f30b6e1c442c0852a872f0e541cb87070c9e1cf4623839319fd0e5e0d3848315f9008e011801b0026008474b87d8872b069c72182c10906008c00d801305fa008420b83950faa1c1c57e87d90eba0df468780a5072d0e5620b83c3034e390c1ca87e4882f0f0c0d38e430eae120c18184170b1a1d1433186e713fe03cc6bf8afd0fc9105e0d38e43078616d426e87e505821d5c2188417092e2d6c2ac848315fe1c1c3ad8d270f32116c6cb87b289bb122c356445b84821324009845b03120904011801305fa09241238a4b1b12042a22dc2ff05fa150404283748787069c721848318b21ed424b84ad0e0a1c1c327873d13fe0f0c2c64417834e120c230849308b612b438287070c9e1cf44ff858d09ba0f0e20b86bd09ae134417f82fd15920f0c2c38ad489bb0c0417e8493034e) (ReplayFast.packedGroup 6 0x440b7801f05921eec059877502c2028c68b82870f210bc600c82eb02d605bc178876309961eec3d3816105a21d4a265c019099604ea178c25d003204ec16584ca84bb006409d825d05e2081c265c28d0ea10bc600c82f112a20bac32342f182d205ac09d82fd09a606bc265854484bb05ac09d816905fa06bc26984cb02de317c12e40198022007c00c82f10eaa2784162809b016a397c3fe85590c661d8a178c4db05de0bc226dc019040e1f243f482070edd006609d8011003e00643c980b30eaa028c3ba416d89422d7209dc13b02da1e0c3a6858f0f1205ac0b784db13d20b4468b878089b705b43c1874d09b61e1c476877e82db05a400c82c502da08042ac858f0fca1e2455d89e08b1f163c3a6c2070e99163e3b689ed0f060b543c484db0f0e12642c749ed8f1205b40b4801913c20b1404d82010ab218ca4f4c2b502d20bb467e86c493c305b40b48bef0031277617686c90dce0bfa4a8c63d09b51dbe322876f0c8d23b6668874c917f125c44348b388ea1062443c3f11d4d21ce0be89ea90bb343c4e34531891e18ea03bc53100ee0d6a139c05f006e13fc614426f84e609bc156485b81d2014c32648478c6a2e9a422c239196520660368c2a902b180411d827a8ff7080c58083b48fef3acc54147f585c60aac11d82268a570f6c295449d85b212720c9c02f03250bce1a882f28fdf0a9c6d847b582de1ed23c6c48d0f1904b6251812c8fc30b7454e47cb890a31d23dfc2cb18891ec62478e868f2f13c4755475d85521d721d0c3a10f2d0f0e27a83c28ee715bc6a346ef85722c5a359c1051cc5126e1538d6287af126c1eb45bd847616ca22ac2d308aa11641e386b30dde0a6c69e40dd85660b5424c85bd05da037458742078ee60b3459b82ef059e1dcc166816d02d21ec410385770f9623743f047b985663a723d8c7730ffa25423cfc2af0cc51dc61ed87708ee71e7c3b987ee8f5f38840798e6c8f3f33443cf47ab8c9e1c1c691478b8572343a3bcc7bf0f5e0a1c3d5477582d605a450281b1140d0fa61f48b031b891dce320815d0f961fec15982ed0d862c2c3ba46979736032c58586c305da0a6c34b45eb85660b5424c8bd305d9136e3fb878b0f7617ac3fa877309b517ae3fb87bb0f1605742f587fb09b517ae14787b889b7120c26584db0bd60acc176893f0d8a1ec432787788d1711f4345477385aa05743b947e985921fa23fcc2d519311e2e3c587f78ede1eee3fc815d0ff61e9e2418c990fd20b243cf400581e600123c5c7a709b6134c30687f702d605bc0b4828f04f21e2c3dd47c38212096a3d3c7c305121fda3c5c2a110291d4e68b8752893b044c24e477993fe03cc74647678146050a170c6c90dce106209dc4d3099605ac0b4813b1c2109b6361895c827737f43128e4b02d604f413e826b0f850066178801904da0a840b7816904ba096c09c85db0b6a04ec0b5826b0c4637f417e8ebf0f1109b609d801905e20b7415084d309b605bc0b4860f195605ac135c26d04d504ee00c82f105ba0a840b7816902761e0412d813f1c9504ee09d816914f904ee0d8816b1511034615f856307d62d6a00cc2f105c21de417882df05ba0b840b5801902d2007c3dd879f0f861e9c40c878b1c9603443b380c3144e28a41348a25048a04ec50f481982d605a40c7817314f1205612d81091ae51fa60b781690fcf32c412e42f185e22cda3d8c7b10fea1ee42e187e88f631f9c3d885bf0f6d200e31282788fcf17042e387e68ffb15dc1668e5e8fcb0b841638b368eeb1f943bc476f82be1dbc31e87fd0f921d8c0ae877505aa36f46ff47fd8ede05743bc87cb05aa0aec17686c316161f923b7c63d0ea21ee40af815d0f5e37043b747fb85aa1de23f9c5410c511fae20084dc8f7f0a0c14687be8fcb35343b347a582522e123c6c5d916251a0e5b884508cd718942a244cd879e31f21efc08102f60732129c5e7186506a60ca8a9c809f0b7c58c8b1b07be094c0d4804f16620f640ad84770cd61c1c2668ea1133919ae25684191ce91336382870716163a8446c8d7b10f5013e0ed8b1b009e0b7c58c82531a2a2c2401e84cc84a70b7c1618253009e07f413081db1a4a13dc11386830cd6056c5da4683811a07f413084f70c6a076c2a78d031ade1e32113c2270eb20882266cbb70fc635d21efc15f014e21d2027cb1b05be076c1618d25166e30d459381ff09f60f7c2668683009d1dae2bb86428d07060c27d82df185600842a785130ed513363d289730041013e16f8b190586076c0ff8251186a2c9c3418629009e04f422884cc8d070b7c67a80210a46358a266c2df0586076c0ff8b2703060f7c58d8d7502be2cdc6d0877d01761a0c3f284cd103221cc1458846899b11dc3f587f3099a07d408988128fe7212408981f48fd712644228aff05b222ca3f2c7fd10160a2c401468382be029c1ed82df1636076c59383df1aea02ec027807102be029c0c2c4970309039607286750959061607286730e120612266c52f1565013e16f82c3166e076c0ff81831b422c9c58d83df1aea1df458c8251186a094c0278d5d12e6133429187e506ee18a405d818309f61a0c19085791cb619040a0810d0fd60f943f6c47717762bb445f47eb814e2172027c2df05862cdc0ed81ff1632094461a84fb1a4a00843d28cf50fca1a0c1bb8c350586)) (q (ReplayFast.packedGroup 6 0x242c228814108a636e21fac4a5135a11dc38d884f10720f4c24b84ad0e0e19243278c2710a6384c079873d0572197c42b86ef0c5e1f042da848b085e0fd454f8a828e370f6438d89d5894a19224e9c7070c9e309c4374919990e213238dc9ad108211dc2528497095a1c1c0b082810c9e309c38d840519d2213238dc843024624645f6465f880a123416685d90f1a197c598871a939702c43fc47fd9be2180c3fe49c99356309c4ba49c18bba0502325c1230946242c325844c937f13d42a149ad87b612944d3c3fb1555268e01e8bb6932b26943c5897492ff25fc43747fb816237dc3fd497f9082316443d497d8816233a3aac2cd0bae1d523fcc7f9015e00624b6c2af0b1d256e1348a9292b3126471e459193ee27ec2c889f8919308f465945c78b8e23224a8c135025e0062452c0c5114924fe73c891996d21e92476c463186d233e2ba856f003d1fe63fc80188f2332343c848c383b607fa459c5db166122ae0638948910b0ccc29c83708b47026466183850ead0bce56682f30b462b1a42dc5350a76007a3a5c2e70e95200e205844e8ceb19d407347f19be21fc432f47fd880a0bc43ab83191d251fe639887248fe315cc2b687568fd32da462e8b468f9f04a461c4699824e1a623d9c2391c4d1e1e238847311851d7e202848b192d171e2e385bf11551a6608e80188c83056c14f443180560a7c32089d308620a7c438815b1cee0fc4667892e886300ac14f864110e21a640ad89d3009e19041638e7708ee1d7c2bb8b35013610c423b87070c9e052415c897e8ebf11dc73b8787095a1d7c4e04699853e00ac320887102b6274c73b88cf08ee1a6438284308ebf1c1c327878b12fd1bfe1528c8504c11a6658587cf12b514160ca8e1686030314180429f935a21c414f82b30a09194e1f9830f06e517e60d0875e853f057414f44158ee6007a14fc41513a5090e35582af05a6075c121829e882b00ac43883f1082a17e4668892e8bf30b34329848f0aee192432f8e8b12fe11dc34c85f88ca711dc3d989c08bf3309c4e54415805621c466d8477199e12b448c8707059a193c20a89a30aee2cc4324865f0bb6269c613896c882b21c4015847708321c14383864f0dc6125c23b80a50f16344c64182f506fa25b42ac86bd1a5210544d345b98002194a201c0f70cb613042dc84030bf21bfa004c68100111f9e2b9856d003d1f961f884770ccd1f3624b80c7099b161426647c9968208fa3ddc2b9029100ae01589d48f67371434cc64f0e0e1062015c02b02be1a623d7c4fd17911e9e3f18bb48f0b15646dc4783968238ba3bcc31b085d1a6601589ad056a21c40ae85058d320bb43618b0b0f0900ae28282eb005514164e989ad0a0a21c43bc8d27125d1de623a88710f4e10643c187071636283c4bf45058ef2120c43880a712fa00ac4ac82d31756141449f8c590f8a26fc36285b5139215643278c4713fe026c3d74779805621c423a82b507e21de23d3c871056a0bb43d386c8805700ac4d689d310e21ecc0ad83db08ea39dc25687070c9e34c449747b78cae1bf23d9c475058a056c73b8b3b0e0e10c23c4c7891a411e9e37388b28d1f10643478d7a8df711d425686fb172d1e563278d428f270fb4667402b935a056c01588708f232c041dc47898e0e193c65a46678932199c3e7402b93a600ac467478787e2376a3c2cd4d119d1e0e16889948d330b54467464d8c9a1a623c0c2c904090bde17b885a81170bdc045465385ee194a004c2f70011196e17b865a8c9b0bdc32646fd85ee1bf236ac2f70da9130617b84c08caf0bdc32b465185ee19423bfc46717e90f4624f80c507a11df61b885211aa51dee182841a8ef3256c24b858e8537161414d4775941e1c1a3b7cce118e10e4e04d8e2081bb03741c9476d96761c1a015c9d50056256a3b4c2c902f208cc3f3476383b63854633857f017613323a2c20916611ac663986fb0f41158e70187068053193c39e802889bf158c15f83d916b50bee24187f8815b2c743a286e709bd00a617b82c1090627fc0a486b101d200a405642f785ee11dc24b82fb0e0e1d8c25644b38bb612ca3b1c3d905ed1d5e30185ff003d0bde17b87f08eab15cc31d475381021a8c03e80188ea316d4598472786da2b7238ac0c31a211b062508bca8d2b05ac00c831b0855179e2f38b308cc30c843e5464b8a42099226ec6c10e4d0bde17b815d0ef511962e184dc85f30c3c38a85b51ad211942ac8abb17390bde32582d50ed2127c17b82f9018a353434a866107ba0f123a6c5610f89192e0af87cc8bf72c2c361864a887b17ec16c8113087911562518c808537031c16983db092e11545ca8419053632bc382474b840e056239ac9cf13b231644c144b3846612ca32ac6ed0f150bee17c82fb0ca91cae1608b5a8e2b122c6cd858d01e61d14442872a8d2f15ac00f45cd891218ea2d6c21d011a36722c7c2d31729137e23a8afe89b70b5434b44d38a2a18942a1401180221eca1c8c0110721132e0088794861b00442d642f18022173215bc011056d04ae008812a84bb00443c2411f8022047a103c0110ef905be008875682d700443a5416980221cd209dc011061900960088714803f004426f4019804a0046008825d05420064175816b027605a417e816f05260a343bc88030f6d0046178820704ba0064175813b02d6) (q (ReplayFast.packedGroup 6 0x2140e8821d03321dcc00f87571c1a0ab2248c427009e076c16284910f4e1ad471a81fe89231354213c2df009e076c1628693065e095c5a08b3f044e0e3c10080b1015e062434c8197010a0ec60a08b770ff1095e19786930a3e0b7c02781db0c7e0b1411e87e316822cfc1138201007a30ac6148c670761004e00980d70367056c0994013836603c409980d9084e004c3b9815b1aca01fc04189bb0ff21034543811d04ae189c3128d6710b5095e1d2807105fa323423b83db04ae0d94226846108d2124c3c884ad013619d212bc0d91561004e21381b301e204cc25283db02b60e94009862506ce095a009c3f91aca26ec04180d90c7e0b1417e82ef027e04f4248801303fa2ac2248c3711602314468c8c8080270ccc1b08491088a18a461d84ff0b9e004a248c5030c4210fc217849108da14f40ef8551040914f61c3875703ba13ea281c62911da330c61d84ff0d6e004e1288012884f04cc06c81b301e20b14213877302b635941d289bb13c614a4313862510b636fc20585b31ace11dc15587f90162038410283cb06c615647148493095a1c24391859e884f04cc06c863f094a11dc1fc83db01c2026c0ad8427147e3a3c45380f31b1a2652213c499118e0f965d588d8874b0f6c28141b381e204cc252815b01ae150404281d302fa07446648e010c7e0b1406c81b3066a2d5c72a8607025233e43f98815028208e42f884270ff20fe434241b386ea0ddc1fc83a50ee60e8c3ab820508a236fc08e873081e324fc09980f103660b1416f83e502b6013c0ed8b7d055a372462b823f0c52131c267854687cb24fc02787c8836704cc6f784a507f604cc078815b07ca35944dd85530c4a0f6c281853d01c206cc05880af1b5213d434c8a870a8e114419b87f88aa70f6c09982ef01e2056c1f28d65058a03643b98553027e04f428187f7006e39240438451002e180c2ff8757119e14046d383b51b92312a2a9c9bb01c2278c04d80b1015e30c423b86991bca3a3a29ec13d18461142281c4771112199c47040f1826603c416f850302b6135429e80b1015e2df434c81db0eb600643f485ad00fa114431281d08a7b0b145a1815b05be076c35a88c30ade0ab43ab8b7d0a6f013c49f823f18ae2d043148b890041135616f804f03b618fc16285370fc62edc0078e0107be0e4429e81950af2135411f8bd48a6f0b7c0ed82c50d6a230c27d8579055a13542a78e15004208fc63081c5023a0502281c2df03b60b14349832f0a3e065c0e78503016202bc3fc869916ee382c0a088cf1d6227aa281c1db11860e3c392817b1c1600620e7c1db18ce0cbc16f804f0c7e0b1411e83b10a7a2e240e789ea8763380405a82ad003a315c707423d85be076c16286b509f6073e2a9857881e304cc16289f1076203c402d815b1c622ea45d0861509f62c9c0ff856f039607143ab87a50c52315c17782ac81e30ec44f8808100fa1fe408e80f10c4a14dc34140f1847a0ec404089f100fa1fe408e840d094a04fc0788239035a073c0fe80d907f60f6c558423d876204fc1d8808113e201f43fc811d081a04cc0ad81af0c7e0b1421a84a501e20aac11e8239040a13ec0d685590ade233c3ab85030c52113c06c83fb07b616d42498a670e3e11dc256862d11491c7e510871f1455229651f88a4876304cc6f789f1026612944fb86270c4a14f429b89ed013602c40578699028223b466183fb01e61a641d88bcb09260f6c74843b186460ec446785cf1ace042a4fbc2c51992074c0e88e0102fa27b405781f70d3205041778b770ff2066c036898d08a127c625283fd07cb0f9455541ad96ae06b422847c985be0b14349832f0f922d0459f8bd502611f2616f81db1aea1a4c00b87c889f7081427d81fe93db0fec07049e996f6233a4f0ce0b119d04d60cf81351709274e0ed80d3176a00340ff8205191a13ec2bc854f181126560628aec931b1d5c6e48dac923319b428c8d9317d9242e5ab86250a3238dc22845cb88ee172a129c48d04a5213e2318d36905f04d409787f88fe30b44169882e8fa70e145f041338c5e04cc25286491166191a3c6c0d90ee51c6e1e6886a8cbf148428a83768c5f12941fc83d9155501ae202844b00d62f2a229cceb010a31b21fac2d1116d0f1628b845085ff123c265413387ea04cc23b82ff10720f144298aff0e0e193c70980f31b0e2754428883901e6214c24b82b90f1a3ab442b43c59d36309a17fc4a502c20fd432f8405078a123417f87070c9e2bec0798ce502461f4c1b08140878b18bc32f8405026611dc1fa8aff0e0a1c1c5a9864f15f60a0448c80f30176361c3e98327078a114c43443c5892e0df41e683c488a7114c43546ef8502213232fc1330c5e274c17f462f8266210217ac0f31b0d04ce1fa862f05ea04cc23b84190e0e193c70980f31b0e2652317c13307b611dc24b84ad0e0e193c4e442f5826625d2060c477092e02941be8d1301820bd2099c9d507b61294099816088a722645838d86826718bc1fa84771a12197c24b84190e0a1c1c5a9864f026637147308afb184e0a044c6809b01e6114a32fc2cd02461fc2099c60705ca321c0998ce917da02ec66188ed08160c9c1998cf90eaa0f243f3801f055615fc2ab462f894a058423b84190e0e193c6e28e6115f6026c0798d0912f2114e091878d0aee123c59887550c42) (ReplayFast.packedGroup 6 0x11dc01e8497026a0bcc5be86430ed6386459886b5032a38545a18cb90722018c04d83690b0e134c3a485ef0aaa05046a780f307963a3a09ac129016a056c16f8135102a24fc4678427176a1ad201ec4cb0266004c09480b5009e056c16f81db058a12945bd81890c861f9c35a81f7040226bc633803d1b5d0626027815b05be0b1431f81350c0e274c12b4013899604cc25280130312013c0ad876b05e62df40cb418982b606245be8e33009e0b7c0ed82c5032e15d44c68783135e07fc28181f909aa14da0cbc2df03b60b1435a8783135d062602782df03b60b14349832f084e2cfc5a0851f07f6233c1c787fb040202bc0c487dd0d32065c1d840138266132c027815b05be076c00982c5094a0fe41ec81cf0c8608f40fb8e3316fa1e9c43c863503fe389c11f8b4100422be45dd423d8d260cbc59f8b410eb2154a0e7c04f02b60b7c0ed82c50c7e073c0fb8b7d0f4e13ec12c81fe839f18fc16f81db047a109c3f181cf1ae9154e16f81db058a1ad47048e2e819720dc065880e875b1cf41d6454b8a2e112a293c2c10d610ff61fe88368a13187457944cf819620ca265c13302b6004c1bec477106e0f6440780cb101e0df416d8836892300e4192447f94b206e452743fd9736203a1d6cc890f290df64ac880e86d3182470b425984b207e206fca3101be279a1b1c1b90a1100ee01d8450833f031c06288a2817f0ea42a240bd85ba2dea01ac0bf017a195a009c4a50266004c01a819f05e6056c1b1802100ca2ed43b586b486c712940998013006a067c179804f02b6076c162821d0c861dac5988e190d6a080427f8e1b013602bc34c8b41176a17bc03e8067080a14f42268d6f061e0dcc24980f307963a42179c693065e147c02781db058a190c59f876b16822cc470c86b5040217bc6338e1b032e02bc3ee816b0d3205020cfc133006a0b7c0ed8013058a1294179812916f602d40cf81f70fce190a0cfc2f3006a04cc197819f0d260b140ed82df16f60e3c6338129016a004c25285870c862cfc2b68201007a30a2179c133006a0d8c0fb80bb009e056c16f81db00260b1425286431c4e18d43d383f907b638cc5be81ff0a0608fc6e484cf168200840328af9038a0bcc1bb8bbb064e27141be86ea85e7076c1d68b7105e6114408687ec86c700d40998693009e0b7c0ed8013058a12943218e27168208fc704838e84b331a411f40b5834202d20fbc1db058a12420efc5c3119500d62e789ad006a004c09984a503be056c06b83f904b204fc09e807f010607da12cc3f902b6035c3218b3106c613244f1825919ee26ea1b1c48f166215dc1b18369181636fc5f58451077204744e543c3880a11fa1d4c3330a2a11421d2c461179d07de3fc8a8719660aac70c864283bf00d4099815b0749070e1bb837309e62e920d6c40b1a190676263854a81db070c4f24035826637bc01a40b58c1609f201dc40b0c1d00d601d8085006a00ec0d684050266004c16284a5010201f409e813f0ff22d7c5fa8a8719660c6415585ab07f60f6c2bb80d904020f0c5584035835a02d4246803b080a00d4042813f085610b42f18320806b00e401a842a816b004c02ec4a50c8500fe02e8061190100ee0d6813305de004c252803b007e190c59885771bee20bc342860b0f1a009201fc1ad007604cc00984a5080a0bbc162803f01c20fec44c830f1afe03b46d68643004a0ccc29c8374807f02c40578699028205ac01f83350b7900fe228806f0a46377c30a403b835a04cc00984a503ee0bbc162803f0c860fe424682c501c204a401d80d90cce050408080b50e6202445bd81df0cbe0ccc29c819d0a4d077e24687e70c76155c012403f8c8604a43418451091a182430587e70aa618ec13881df004900ee202803f007610aa0fbc1ad0266004c25281f705de0b141fc80e10c86123406c83a917be1f8c38f801d03ba05e40fe82ad18ae18ea1d4c48d080a10b4215863507520ddc29c80251bbe077c5f5855687532d5c5ec81d083ef04cc00984a507fa07dc07041ad8f2206b41d48129010216ca1d4c1ad0f2204cc1778013094a26b432180d90aee37dc3b9882f0d0a1824305801f0a7e1bfa0d6c1ad010a26b20d6c7910b9e04cc1778013135a1fa40a083a91662123c2bb80d90ee606b46648539099506b62ee8ddd035a11441b181d0875304cc00982c5094a28341d4862c8fd3049c08e871f02f61fe23e4c609003d16b620585ac8f233a7c2e7471f83a6073429c8b668d0b09f4342827a8dff05f40e946858472066c3fc460382f21bfa2decb570b7907de3f182ef0c06133c342851907be073471f8643016a07dc713801d047d1a1617782c51c02074c66480b503ee0074717468396d216f22d9c07d0b6518b66fb80af0d32050431685dd02f2332471f8c7716ae1f54228467596d231b413e4667866a066c037462d81621fe40d681cd03ee2dda097c12f1089185659886428c072d9c2a945cf87b62aaa2dec5530a2e07422d9c13f108a1fe22d6c6090b79154e0e889bf039914f60e881cd09ea2e8a248c6b5134608020dbc0c5018e229a0d9c9e7036e2a22078cab303722a22031c06500b60742009c133058a03c400981db009e0b7c0d98427092213547198503135e2ed459f806700c606242288cf50401140e0ed82c5191e1ad226ac42705be076c16285411686))))) (q (q (q (ReplayFast.packedGroup 6 0xb8623982e110550be6293892c831f063c02082f88657202c3ff8809092e109a17cc013057f203c668889e84ff2034668889c846321a443386b110c5014e16084991982391425586ed00a5075e37687a08377208c2138852834f12b46918564831f02fc099cb9b07b2331a05fc93d00f702fc0208231026601ec453849908ea096441b83f1095a1c140eb8b0b171a2512099c63f12c901ee03d88a70c5612640dd407b914e04cc24c807a826718fc41a40e5880203dc2dd832b0cb610e42fe84c0817f08c405f80410266228c16180e512a6069c47f8259031e19ea0d3c8330932132c667894d07960fb417c894a81cb0b0c072825909321e840c7c7050e0e2c2c63f8b8d04662502099c0bf046204cc12c84751d0a1c1c16183ac80ef0c1403b4133808202fc118813309320b0c23a818f082602b43c7881d05820fc425687050e0e2c2c3278c7f046623e416c81a700a605420c7c18f11f6207411ec3f10edd063e15f86b1110e20c2099c801058611d4693888b04b23a141d6870681170f4c256405380a6022c0a340bf808208c4453813309320b0c41a83f1095e1c145858cd5120209645c689430466063c11e8179017e25520c7c9610586237c349852f106a035c0628a328267258c24c847709561c1438387091616193c3798723031e09645c6827f128a20dc20083f1046608f44708c8b0ab20dfc14c8149028e343c35e809b01e6253c1bd84b9091e04cc1dc437f819605420c7c499031d09fe4a287bf12ad08c60208b86845f04a4305827d0a4a1142107c52d0bba16742ae855f0b0208bc37e41d78c5a1c1a0ddc8371206221c4b2418f906e01ee66a8902808301ec020815b129103960eb883280f7063c020871f0a56063c020825902b607a43d680e512e2000623b849507e212b438487230b0619cc3828b530dce031c2c284cd0ee21a14597859d0b360f1c201809d0142000403d85b909c211741bf86690e3a1b542b485b70bee08c42d240e5892a186423b83f1095a1c2439186730e0a2d4c35780c70b0a1dc4072820f0b3a166c1e480a109c206ec13f452b831e0104295871f82b620e2295c18f0082056c29546cb814a028c483452b8a562412301c10909d70b2430144d1988e33fc04d8784831f063c0fbc15b13a9063e0ad804110b218640fb8921002613ac66d898b07e211dc25687090e4619cc3828b530d5e22ac3b88585041e03941e480a10b3a166c0c78eb483ef349c0fb84d1136a15644d282cb0bb614c230bc65f0c2d1b264ad8a6e8d0b0f6c06387d10831040e0a981028c631cf432782c1188e27fc318809b01e615643d4462d858636122c7c28912cd162624785770c5907760ee87248083010417589d4879b1c1c3278dc5129d07be6658dc483af334447f41338b6a1dea020c041106e075c12c84950ef101060eb8259026607bc49e849500823a0434e41ef8e3e09620ebc133079a20dc42084770bb60b2c16982b30f720bb407986c504c2193c35581711cc220ac0db81d710d61a140f743cd8536334448142e1879a32920fbc1d703ed0ad6170858882671b240998259092a1b2c41f882d08ea0ad42c746cb8e3e24f2099c6c90e92207c41f882d1d761b2c09947498d920a6c49d8d2711ed1b2636484eb0e921e0c3f882b505da1b1416483ac8f070ad423a8259092a0fc45ad84ad0ab2365c38347498d92096424a8749106a1de623b82b30b1f0f642c7474989d6125438f894305a21a7238fc4950e3d1c9e16982b313b91c7e1f882b308ee163a364c6c912ca240c69388368d930acc16982ed0d8a1b2432786e70dfe11d464c802310551bfe49c8cd710f513ae16482e5046613ac6028dad02dd18063008da4847b05e4164825b03b203cc2da823c8df7165c559469589161a52064c11b1be500a6064805300511bae6fd82ec801f003c00581368c2339fc4fa44558c22377c29084548263155409846a7847204046494693846639642a28be50a2a1f82342c5590a611a0e3028e2c8ccf15d4012462d9d161922201c3d50fad08be117840284870ed41db831b070600620a1c64f0486050a30acb0d029d178e24f814e85ff15c417f45dd8a5a0f542cf45cf855608dc11345998a5e322c1e08598817f08cc3e14079817e1522028c35900a2194403c45c381fe041400c45bd89063262232c40108c9060e0c180188b670b043de45ab83b60b8c3d9457586f2145c1b9408b81d2022a195c32b065a1eda2b2c3f1100d154e14c8d0e89530784254453785620abc486404184660b9471381dd059236b4020412b994a208a020c5db180a01040b7812b05291416168899089ab21ac6688928872f0e5c25741f38aca0ac4353829d03e5132e1f386fa886f065465c8279021a10dc3f744a985c62eb20f9cca5015607ca1e6c3cd1995109e15f86b0836f0294055882a819706dc06543f59232242a03bc3ef00ed0ec60178bf0847b125411e438f8c4a152212ac2551bd10da61718504865f041c3bc427386c21c9a0e2c1c504e50bce16a83f484b3004c21842578c461f520d4c2e30351064e2748192847f0b043e0423d88e212a20fbc2bd0f8d06f60df8eb8804f06f401341cf85a60b54453419785a620da0c4c099003104d61ed871a82670b4c4ae40b5870a39c201ec2b910f9004e09984cb05be076c16284a502b6013c0098129016a) (ReplayFast.packedGroup 6 0x2e3448a40a99d7626d2011c2331a39003e007801b0152227a007c49901fa006c23b84ab0e1e199400780f70046014e1598102804703f400780a90c7e2482007c49908ee003c16a84d6801f126423b84ab0e0a1be40548053020a24b44978023001d041649b843101da2452029c0fd0152014c48a81931055014e165823305c6062402988d111b606ec49040a98152006c15f40f78596062425940a98bd602a424c8cd510dd02a607e80a90932335431f88588153126466a8879093211dc25587050df2335400780a910e21274011884c8153126466a80a9109a0b8c02940a988ee126425587070c9e39ac0798cd505b239143b2810d07b202a46f5886081531c1c3278e7b015239ac07b809f0222043a07ec0fd020a20aa087c6570e121c8c107410581fa02b443d40fd81fa11dc24c84ab0e0e193c1ed8c41018a0a640fa8185028e04340388de482070bcc17640ff8c0e1f3a029c19511d1008e11981a90a563472007c0ff001e008c43c82cb00a62134145881a81ff03f424c870b0e1219cc0078071034903f623b80fd07b20e5a07ec01b113d014e11981a28047008c081800f0036090423b80ff0826042408c849909561c1c32781050586234411980530ec220a442583ed084e0b6404f80a91c8a330408782f701f9014e1208109058623441198477093212ac383873d0826044c23b88210e9e0b64029410588ee126425587070e7a193c42b81050255046623b880d0ffe159c4038e990e7a0416654863081ff008c23b8103001e006c07f82c3020a126425587070e121c3c327872307da026c08c88770ec220a443681d7057a109c04f80a901ee08c407988d1046608d442582d91c8a330408880bb0cae0ee41ec8011041e217a08cc49908ee193c1f6809b0e7a0b0463f89ff19fe08b411980f30ab206640b481d703d608c435f83b505b20f2c08c4169904a31c441341058036008c19540ff81fe1264402402382d20424081800f0036060416188d10466008c24c810519aa064c4894113822639f2082c49908ea12ac383873d021232a46c74023803609fc00d847702d204143838022820b193c39e8c470b1a07dc082418188ee06ac24c818119aa126425587070e7a193c65a858d122e07de2da86308357334444741a3831223420c0ccd5123d05a60c08168832711dc34741818932335424c82f882d3006c13f801b117e226c11e889482070bac08141138b6a363a082c0a50146224a076c2d9022610f422b8e4480d325cc0d5851906ed003e252801b001e01743998189027205a4076806913c615241d48545098e1794277860f11da39a2034c97300d2068c228803b0cee377c2308237042103b6252801b001e1ccc0c48139020a05a421880ed08ba39ba007c4a5003605840a0801b094a1ccc02e81690376003c09381811b2a0f245d2819283770b7c1198ca10d261aec2e985f913c505a600d8168833330943d7826083270b7c71980d3132e061c0f0849b1b9e1322034c973098206aa007c00f132e0a9c11a8068831308cc12784a90b8503b64b980ed17ca184c1ca40ed81da357c2644069801e04dc4cb8d6f00d22fa20c0c9e3099203b44b98d5e82d330c440d8cd511b503b625283fb07b203b208cc84909b2210a081c4a50036058207fc8550376215a06dc1930da60ec200dc4a502b6006c32340cf87f60eca00dc2cb003608cc090824f0d522ef40f081a10b8605a200dc3d902b6040c06781f70bb614bc14f849508ee12b4383864f025602dc25283f9142a006c0db8504819f0f6c08180b70a1e07dc2ed852f094a0fe406d80cf0fbd036e257870f0cca040c05b81f70bb6143c4a3852f02b612941fc80cf1722046475e8b6b030203fc09f820701b506062ed8947096a060415582350afa08ac10385510311046605b8303134a0acc28282ec819f02142a0837701b618a429080cf16b9040e1ec815b03ee176c297829f092a046423b84ad0e0e193c2878947059614c408184a5052e0fec0cc801b05a2213214bc7070c9e1c1437c80850a8218a46bc85f5064e0d0421c8141080203cc57d885282330f6c14b41038232346420b81030e960ebc1dc811e852f0b2c0fb85db0a62143c4a38297023234642ef84171b96040c3a583af1a0204f406d4297895e1c1c32787050df20b2c0fb85db0a62143c0ad852f053e12942ae89a6833309042ed8947059614c464d856b05fe0e240d786190c562bac565829709d21ae4368872f0326172452b84cd0b4204e40cc86c88abb02142a086291af217d419383410872050420080f315f626aa287c62f03ee176c16582e705fe143c29882350b9e033406782070b86098401b88168a5f128c0918a870e96041469c826085c30b84435412b82562142076c0ed15590eb642583ad199e244a295c10d0bd1149e4078cbf113d13861f883eb10bd1336213890e8333066400f414588ee334c0a244cb92e636d4260c52308a10bfe26184c505fd0cae195880c8207040c103448f869a2b7206fc0df155511ce2318c6a844b089411085130eb911766168e50884f0af423b8146880714e429f801e83e3193c23b83ec82ff05fc0f882a482d30b9c5ea816904bd0fb66238e7b10510f266078433044900ee01d844c8773078439243ad87e2212a1bfc37b1939063e0c7843085f324e417c893683af159c65281d710d9)) (q (ReplayFast.packedGroup 6 0x1c14383864f03ba00ac5a987cd118d077606588ae8267073c3cf40cb8f16231a05fc1e3019604cc0f5895703e2259405f83f108ea126425682bb0e0e193c75185590916129462381dd0b6507c623b80cb03c604cc0f5895707e202fc24c84a5095a1c1c32780050aee384c3dd80f301363884555839b025507ae05f83f10932172a0f1c7e5026704cc41b40cb81961f9405f849902d2253a0c1c8410e3625b2065c83708ee0b6c0658cc0823f0b242548189046630641278182822b081c028811e81cb125c20080e5065a045421d41dd88d60e4a0ebc013000906ee23a83db0eea12b20d5c1db058a27a435a419384b200120a4cd7b1b86262a087cd81138103e63f589aa81eb21e4142884c81a303140718c63029902b61d78724815326f44db849707a6172a04fc94905ae262a045c2d905aa262203dc48b0485014605781dc8057090403d401b8682114a002c09f0036001424c810e800b001401580a900360144491830f08ee106424587070c9e1cf4068893880a3006c4154005805602a4056801b001e01444868005093211dc41583db124612b4383864f125e0bd4709400588ee003c44687ff112e224415c8419000a361a028c00f003602a423b802b1d0a1c1c327890d1246384c3dd830f01e6026c0958635085d00ae054848b0036022c028802b080a11dc24b84ab0e0e16cc49c40518036014404f847702920f4c24c84ad0e0a2c2c49b852d001e02a4045890d0e0e193c70980f3068612941fd82c70f6220ac4978d7b078624545728bd90252134c228409f815a0afa045c0510152122c056801b07a60d0c25283fb0cf61c2436f87070c9e1c145a98477001e227c415890d126e1eec06283290a5a026c1eb837f06b1014605481490c7e11dc245801b00a200ac24b808b0e0e08fc49c4051829202a4056801b0cf61c1c327863f068611dc245800f094a0fac1fd805112720b047518c470b66156404d8c6a80a32234507889c8037014400d847709320f6466784ad0e0e193c07e8e7a80a303d402880a9061e006c23b809f0932003c66a83d9095a1c1c32781f1084e026c079812b16c234aa07ac05101520c3c23b8aff0e0e193c2138e7b01e6026c69586350255034626885b2813f006c0a4863f013e334443d405180a23344430409f8932137a028c0510036126406840518356006c23b849903ae12ac383864f1cf6027c04d87090e461b7c00781bb03c60af40c980f501f206bc3c984a507d614b4170876500a20c143438ad880a301441ad41e389321e4c42041bb803612643c9800f1082006c24c87930376075e24c879310f106ee148881a8357052431f801b08ee126427084ad0e0e193c37f4005800a1c1a00dc0ad092e006a089c3e71995043e089810e83470ae40d141a987e2332a0d1c47101f6064a0ccc5630cf5019603280688327126427184aa831f00bc0b1864d187906161508de28303046c35341698f561e2a0a4c0ad170d051e246842c826b268407d896a81df03bc08540c99c720b8c0648018825736e45af4123891610b42178409020b0c6c3a540cf891611b41c18694817310142518123089a2f2c2908b810702009444c8e930c96343405c82a10a6102b60678135015a334424b810e819f056c05480cf020a122c007829f0946048c202844d179604ac64386a70c96019c1878d7f11321a5436b825d177e0e0c70e412b8152033c14f84a302462f2c202844d020a122c056845511323a4c5f0864b18da0e7c1cd80e0820b190424584a3024610142268bcb0ffa0e045f040ad905602b409a8497020902b605480cf10e2056c42c800f108202b408cc28f10f102b624b84050159044e41583e71251043e23b800f105624a448686550959041666784770af621aa07bc1070636366439640cf819e0f6424a810508ee12b4383864f01ee1e2c26a410582b6033c1ec849508ee12b4383864f0256398407ec1b710d5033e0ad80cf01fa12541ec80f7199e24dc147892081fb216443c828f01ed033e24a810502b603f405481210d4e1294067810f08ee02a409086a707b203dc66784ad05722484383829b0c9e240c0a48147040e026c079828d077205043a988da821f056c08788590e4e20da087c4a501521254082815b01fa048435380cf0e96119c056c477001e0f6442c8537105612b4056870710f6193c2ec814701e62fd2067c48b001a002c083831b0d2a050423580330106033a07ec0fd122904160ad849501ee04141ed8ccf05022482082c0f705022162054c0a9020a02a4437410599a224b2054c00f0152193c38384970f4103de007884119a22432054cc271082346c486405d902a32e413e827b183e068415181e3003e175c6e8401b99aa203a007c4770482003c0c7804100f604cc087400f894a006c007805d020a24ac08c802b092a11dc05480f680bb11dc02e80a9003610c4087c49501ef1c2c383864f0a4d0176007825300b902a624c870b0036129403987070e7a003c08785e101ee042408984b901522482089c0f7094a003c087892b023200ac3828b0b171a1c1c24c811312290466084875f0fbe15040428b75028211241fc837682271cf458e83ac821f03dc02e41058c7e058207bc4990e1603dc007825308621efc24c870516162e3407eccd5109903de00782530862126407b87050e1503de00787bf1616) (q (ReplayFast.packedGroup 6 0x7ae1b68039064500060008df883c7000439a41df800237b20eec0011141075e0008864839700044cc41bb8002273a0d4c0011211069e000896e834700044c041998002260a0c9c0011265060e000892482d30004498414f800223ca0a6c00111d5051600089b082670004469412b8002270a08ac00113b1044e00089d6820b000443a40fb800224d207cc001137103d615e876681db390462440e58c52191206ec5531a99032e0b78e22818300044eb8999050a260a05fc00112bd02a627a81cb0a8d00a6014814e814f0c3c6a786350851028605088a90b7e22b2050c5c103bd027628485b50c36187457a40778c2201dc572835315a101de1ab8e66809f171c46a40418c3e2aca015c47b19310086171824f1c720aac11d8bfb0eb5003e0ca8dd2800b029c000c021094a00140078001009e36ca010c193092a11dc02082b300420b4403b804100420b441598477032612543318005001e000402784a50b12010401082d1056611dc0c984950e362e52010c04108ee0014007800103b600840158193092a013c252899d109a16241f881ef132101de331887a808311dc002800f0002076c01082e70056064c24a804f094a26d442c858907e236844d28e57095a1c1c384864f0ce6344c07980410bb6367c22d820701ce01c46c08140808300140078001009e2752015c2c90d510086002800f0002013c5c340138b56047a002c01300820012009c193092a001423a802b00420004252884112ea1e241f8872b01ba1a744bc84ad0ab222bc168870712d2193c39e8181024227fc623858d01e6026c2da8e21139a11a408240058326125403b8001000a076c009847700560084420898707e218fc25687051616056c4578b8d12d202745988e190ba202a204ec02100ee056c45788410326125423b802107e212b4383864f12f2343c14c8c4080ef064c24a800508ee00ac0108841035221044c389751b8a02844bc404181960012015c021094a210401589871a4e24340658646805711dc010897b000200140c98013092a19ec20087070c9e1bcc0158b310aee16d420d8305008225d431f809d130a25a421e815b115d0106730809b18360dec38c402b8042064c33d87070dc6193c3828841018225e2010c02b004202fc0c9867b0e0a2c2c0028077019626745c6804080ef11dc0c9867b0e0e193c70980f30e7a0ae424a800500021294072858d0b6a03b4687807717ea0cbc233840902c20454091407780ee0a044c840ed8dde2162072c9b505022672065c00104b20b143b6867a817f02fc0008021000a064c162849502b611dc15c867b0e0a1c1c585864f16761eec04d80010d6a0b140ed84fb05c607fc0fc87f50176129446c887b10ba05340d5876b021a1a0a05fcd09004300ac0108477000200140c984950cf61c1c32787bb013602fc31f86b50aee03d43c589c5132203b45a540bf814201dc14089911b8a2132010c00105c611dc015800503260b340ed867b0e0e193c3dd809b017e1ad40ad84fb0ada02f400f82270342008467a851304fa38cc09e8ced0a0502fe0028477032619ec383864f1c261c145a98495014201dc05f878b051e09244e285d9157102fe0c9849500ee0014000886b0ec60a3440d40a985c610dc5fd8e14805700ac0c981990cf61dd44e8402b832611dc24a84ab0e0e193c0158001000a0b340ed85770f76026c102409d858e00140ed863f166215dc66c89db10e62fcc1b485ee8083056c46c402b83260394015809d050201040cc89928083064c0728477092a12ac383864f013a2754020878b015101060c98001051a01042a08d4a80830664477402b88ee064c24a84ab0e0e193c015815b019500ae23b8193092a12ac383864f03461e2c4de4001832600040ad80bf000212540158041129220dc0dd800512ca11dc57f80a1079902fe0158001008206644ab40a1894a1d12015c001008200ac00282590eea19ea03bc0a110b100ae03b80010082090400280bf05d603e40158001008211dc15782b4805721ec702802a81f30b4c12c849508ee1e7c07240bf800202fc0ad8005094a1d144da40bf8002010405f800504b226d43a880f880ef0004020824108ee001412c849500ee0b4c3cf8259092a11dc0c140e5833221ba05fc15b000101de0028259092a0004020807702b6028672b89a508ee044c3dd409d892a26ac72b80fb028901de0ad88588057216408c88408003064c24a800102d20df41f880bf005622bc00781090bce236423b872b095a156438387090c9e1cf436f8c470b1a026c2da82631a6a27344448077118100ae05f8495000205a41be83f1094a11dc25687070c9e1cf470987bb01e6026c01588d90b1a347c67f402b817e05a4000847706fa0fc424a84ad0e0e193c3dd809b1c2603cc0028133117a0b1421a85771662381446b812b061e2304142852d040a080c55988b705de0aac39b8b8904f100060c9816906fa02fc0d3802b001e0b2424a83f10eee233433d87050e0e1be4327873d0002236463f84a7188e27fc67f82330b8a028404e855b01ca22da000c777001e07a4459800111ad069e1be80bf092a0fc446685cb115d05a60d381d71cee0df405f88c702d2348c384872307ca00141f887bf0c0634a445b88890ab20a1c64588bd0c7e235a0b4c8af02d2231a0d3c0bf06fa1e1c0eb8e77034e) (ReplayFast.packedGroup 6 0x19740228501020a2ee419280d50272168c06940d5885a0bc4069c84101ca2162066c021020a05b42808045177201240338095064a01b400c8409197a11b204ac52500da0ebc1ce83ab0772041404a801880cf1404022881916d2012403385250dee034c06a8bb902da04dc0a080cd18a203bc1c08586819b149437b8141043601b40b58421019904de280804510322da40248067043603540368bd708821a64066c0cd02610396140828f10910356010810481a7140402285250dee33c45b48021103201240ca80670436085c66482550282086c036810501a62f5c098869881a7057403680b3019a00742208136819b2ee40b6839f0e7e11b2033c35d012501260228b6906ba2064024821d00ce024e558819f0475019e2928bf700ce31441d58049042a086401080450a02149437b808d019a119c04980d3031607ec4f040d3846a095465940cd87560e74236840b119e2f1412a8140812b2d740b68c5a8093019c6288021008a14942808b5700920254066839d01a62f8406b84a3183a11b44be818a81a714945fb40cd8a022da4010806718a2012404a835d0a4a2fdc5ab852500da2f6c2398c9f076e113c1c087c8812b121c082404996ae14940368048811b11042238d0c80cf02342108067008a0084080809380da006404a810502da11b2046c5250dee0504292806700da054c06980cc80cf00842428104804301145b4835d19e2140429286f700da019c070808d064a024c0108b570302006404a813b01aa1ce4072413b808a023428083250a4a1bdc5b4835d00ce034c070412d83f609ba072c46d02ae035a010c52500da034c06a8141020205ac1038095084a05b4010816081ab04e40a980cd090a00dc0b040cd885a314c06640d3880a2fda049c08d0a02011419285250dee2da41ae806701c201b45e28ceb000a054c0b68093019b2dcc20f40938fb22fda046c501008a149437b8b6906ba019c070806d011a2f140028bb902da024c2368b5d07020e0c5b9801f003203540aa81531192085412a4093808a2da41ae85010a4a1bdc033808d178a00145dc816d01c211ac0498c5b17ed024e0468bc5008a149437b8b6906ba019c070806d0032024c0aa8153019a2d745ab843f0529024e02285250dee2da41ae806701c201b400c8093011a2f1406982550432035a069c0e1028211045fb408d808a2da418785010a4a1bdc1ae8cf100ce038440c817901a60074049809502160234231846708e615bc46781fb0aee0adc2d485b1055a3954072408d86ba0384292806d011a04b42238140825b34342368391090e0b1440b816081a7149437b835d01c201b400c808d01a60354096821d0ee61d5c09d408d86ba2fdc0704067808a149403685010336023400c8bb71ac2019c1cf8b8f16b9019e206840f00ce10520cfcab10b2a165c561416d8a4a01b40b6419b8a4a1bdc5b4835d01bd03f607e89288327067c267880a82fb0ea4662417b840a01de03b837900c505ce1f0806282e312240f7402980521e8a07fc0ff1ac905361948062827705740ad864881f30ddc0fa8062817b0c1c03140a1800a028401b81a900df01bc0a740a1829e09040b98291048a091c01b80a10c7e366c0c9406f82e60662031c06300de267a058c0a51a9101be0af80f880530b542de86c30d8a2c2c014406380c6230458888608053127c16a80291a7d018e0ae80f880b71b2c41d405186423abc18f40478b1613f409d841f07020c82007c2e3001d00de01b81cb008e07bc1418198806f011c0f78199006e045431f8291022500de0ad813300a204141628b3b0ce2084c0f7862b03c6041402882dd03ae076c02381af058a140c0d581ff006e0cbc18d81a116de277c0a6405182b604cc05f81ef0332011c0d781050522044c31f8d65022a10c45078d40808f053c010c02102b607bc0828199026602fc023812b014a1e2c34486730e29011e0f781990572008405f815b0266041416280470182072c089863f03aa0452023c021017e056c09981ef03320bbc06b805117361a443278c2703760604245805b003205ac040817b0162011a02dc12500fa066c114827d04ee0744037817d0b5e189428a87b50c1a1dcc2aa8be080430414177815b03de0b140ed81dd18ce1a8c70a857f167e066409982b9093e0f440958021022a2cec3218691086e189467a80630721008615c81db058a319c05e819507be3854351863f1c4e08b459885770b6a2fe44f586b5072205c404d805b004214f41268d8683bb03040ee863f022507760ad810502660b140e58cb70229075e0958bab02290756241891107ba1614741809b03aa1c82060c105000a1864060406780ce2f5a0d3c2b90566069a0a1c0bf028603ea063c0c5018e07720c1c0a503ae060a0a1c2af0146050a098c1e119c602641108b3f168204c20facd5503ea07dc4f941d383a6328c0e6423d95821654562423b957a164c55f414d86ea05320ebc0a30156075a07ec1e9014603f2021c6610f96010c7464231863a22c43cc422b828a0b4c05f422792ee0a044c742258ae21a5a107c03917a108162a285750a9107e62aa83b683ef0d2c4fe41f586ae123a0f8cc9b063e162c29841a3839208920bac17513cd05a64f38aa5069e2aca050c16902e6068a027c0a1009d07be002810482ff05fc0f28018829b39740e889e30299)))) (q (q (ReplayFast.packedGroup 6 0x2b9206ac0ef02762b72000c0d50001066e10a800083333a540004195871600020c5c18b0001064e5cf8000830706dc000416d82da0002036c06d000106065a7800082df2c14000405180a20002021c043000105862e6800082bf1b04000415d8f3a00020a6c7cb00010516746800082672f1c000412b96aa000208ac4a10001044e2428000820b057c00040fb82ba000207ac3f30001038e31e800081a312ec00040cb896e0002061c489000103062438000817f12f400040bb8002147c243875903f2007a05cc4c3064501ce44f8d2711b101be0aa817310d501360fa8000806f194c000c0010209003e2a482070a8500166378b571aa203e2000c0b9009a04cc0008073093e02e400282b9006e09041ee80c501f6028c38180e31bb2034422c866f0ce20a740868b530d560f1c0f6857f001e01ba000c0bf0172013410580c301ae000205cc0b900e618fc0608112817301cc01b80b8800303640008a348173045469380fa80e701cc0a24005800a0662039c2eb0c8e07bc17581a700e6013432481df05da2374362864f0256066461383dd037602e41048e05086203ec06580f501e6058405d842f07f631940a68bc503fe2a0a0b0c2091a55056e0aa830082b3070462340d5881a0e2a067cbcd033d01ee03d83fb097a01ee49f8129019e114403d80c701f101ee09480cf08a201ec49f815b027e031c0ab8bbb15d6295c1248984819f04a433a8b69025209f45b4860b088a10fc1328b71019e01dc06a839f0fc5035607081d113c6206a067c93f018f15241038b4480f704a403d84a1097a031c3608c810c1631b45b8800b1892011e0238076818f04a4063845116d209f2063c0c70c6e01ec25e860b1892033c6368b7100ee002c0f840cf80f6031c3058c490c1218dc31a84bd02ba24fc094838b01f211ac09f80a102b2393c62785ef0b0e13fc06780b70fc61e9c01981d5010e38540c980d501ef055455840d5833621aa067c20301aa072a063c07b02be24fc32240a1807207c203dc04d02c207bc0b7840503020414026893f025200dc1fd864302aa060c31a80f719762a0c0508229019e01ec1d288fd032a031c517416f927e17b46278cd90c6a0fec62485870125056e09f8ca104c20a8475888e882b308cc0ac822f094204a467b8ca118321aec75888e504fa2ef415486090d9a007c06c86751bae155a0acc4a102520424640867519ed053e16a861482870acc0a186eb1081050e159810502ba203c0a1882b059236141024143820a057417d880e824721ec144884d02860a3c42087690245050e082882b02ba0a244268129101e0a3c420823305aa09b458583fd1a3a048e149881a82430a24426404d82b619240ad804c81cf055407340bb8efe048a026c04d0c8e08240a28143009a180424680bb024207bc0cc80fb051a07cc0a7812b1972371c30282a3044a18ea0a1c04d0c0204143238209091a02ec0a281ef034e08ac17686c50197050c0cc40bb8eaa0b3431d856d0fce032c0b78bae80bb0f74555404d809a03640008ab6809b0b94090804d02b2124c643843102b607bc32488150c8e051402e86050c4206ec0cc8401184e1a34146814f08be371c09582a3044a14c202ec221086101360ad81050c8e192409082e5017608642518607034601340a2805d07d204aa026ccf9047224fc3038cef1aca01346f54219886202ec082815b0c92191c09081450432088613e8b59072908661f48621037604ac23e83dd16621c0c07d406f80de03ea10ac48717f9084e5738ad301de2b7a108ca490c36291a0c1c105006e02dc0c18a0a840f08441038aaa842314fc1dd411d823a2b2a0f5c1eb154904764f2811d154507de2c981f6840f14fc0ab41f7954203bc553401583ee00545b842058d8a39320ffca5304962b6a0fec3cf073213742cf41fb85aa0acc478810283ef131418c83868347181c09488ec832b378416f819506aa36ec0e684f11236068a0fac4bd01f107ae4f3811d1535079e5598a9b01fa2a920a3c4f90af2051c24841e38a9a1b520eec41f1515075e37280b083ab28f451d812d1481072e50d8a1101fa284a085c255021506de2508b808357057c08241a983ce30441db419f8b5a08920cdc173014f0394572407f861e029c0678429070201fc333418b890a3252036c4a100da32020bac343061505c61a1830882d30d0c198406387c6018a0abc3d500c505561f7806282a70d4c031413b86a2018a09bc34d00c504b61a58062823b0d2403140fd868e018a077c34500c503b61ab806281cb14b403140d1893e034206ac1b701f9033631380ec816b05c4108409f9d02027a056c4f303d5025e0b88e68812b18f40f7405d85c60172036c48509421b042028e8d0a4210ac5b8800b008d01ae0318175171605a2033c40500d62f2c08e80ce809317fc40140218a2a19aa00dc5250a02011440c8b6906ba008404a809300da01240828bb902da006c5ab80ad064a019c2a8801f16ba0e1c2d68609012e1754661812d0315019e033846c815b2ee45ae8099003e0e0462d801903ca02b405a40998b5a182435b8cc30706254204ac01b01b1019e2028b5c8037019c6858045004201240338095003607f405b401b80421404022804900ce02541928cf1032a149403680cd03c202642a88b5d003e035400d840681ab078404c855108d6) (q (ReplayFast.packedGroup 6 0x20402881bb004e271c0428081027e01440dd806f004e010403d807d00e221ac07d81051322231c4d2828105f625e44948159150e05e416487311b99009e013808500820e240b985610d5a0094567402781c6005443d4025802a021405e8389004a02dc41280ab14290096042807b108601040138203004a37d2013c179107a0a040d58852804b023c020819f040220f4162828110a5005604280631555003e13583dd102500360068517001d00360128d95004a0054543800d0082045402185151bbe031c5d8803b012e009a021c041022a112c32280970c6e102c2318451024e04f40868beb01f6009400a8a87001a011c025804f008614e4201875d0aae014c0e68c2101be20ac046880e80a70944156821f154a2aac1df8a30809f0ba44d481cd04a20ab40bf8403035201aa025c54903862f940bd8c25054a394412d82a70446027c47382b302061b0c585881b0be6052c4414047812e18dc359873109d61e0400c817b015e1e6a021c71703a6313410981f70239009e042812706e60454221825704c2314406e8b82804b005408a813908a2145401d4015950e010408a807b025208bc0ca845108c611ac00a813f06e613cc18680790c8a025c31b8423045207342e181e504e1005611781291b2a37ac2a2400d880a044c08a804f001a04fc09c8107179606642908025014a011c5f08077002a010a012c00d0272066408a8bcb0a42041c084813f009e044c020833502d6009403b8c13062a2f843228385012218ac0b0801f0b0e012c16685a101c216445dd8a83124e009c50b40258a42044c61f814d0f2e1f4c012400d809e10140a28193001a0c5c0298c3f02ba066428a81291bbd014e2028193001a03941b0805308920502029c145080a064c00680e506660c5c08a815f0d32107c1c280250c8900362028193028a013c08a80a503160394006800b0e22107a027c405022a013c6c381450326029418d806701ca14846008046809f10140898115027e04e408481011796013c44c830f00fe1e5c03b404f8272066408a8bcb0a4204fc2028041014a01dc0c183190702007c5a080928083045405880c3008210146868e9280830454058804f00e604140be85770ad615c4020808b00a620ac046810d00f20ea42018deb019e00ec205833501ba170c069405381160104058817d0ae215ac2bb8115009e01cc07d8105013a01e41d484031bd6033c01d840b02920cd406e86911616170c32786c300a6272204ec04f093e03140458041016205f4061807301f60414086813d024e04a404e80a1042207ec4d940a1827a022c05884430682069204ec5710ad615dc060811516e638cc236840b044a100c28c81871ca207ec473408b808202c40be85770186013c03980fb020a01ec0d180c716f2043409e808b013a03140ab8211023a38cc64d409d9056023624f814f10b1022e43c808b093e07ec0ad80a3123901060be86390082023405080d50082030c058817d0c720234050807b009e01cc0828c0118da059c04e81810136022c6ec8878811b010405880f900ee326c046820e808305f4058804101f201dc04681ac808302c40be85710aee030c08a8073027e04f40418085030e0104112840b1192048a020c33308a233d429182fd11ea2eec020823c82fb0414039864482cf02c408a846b073a2fac683851700ed048e06e8073022a1a6400c844d066a03cc0528c9b00ed03760608b32818701cc0828bdc8163030c08289a5020a030c42c804f0ab202c437086e916161a3406e40e1879e03361ee886a8187030c588804e818701cc43c80cd10d607cc41580c3051e2102061c5730ada18e431a807304a6367c19280c302f604fc09e825f00f208dc5dd801f02fa05ca061c57304a618d46cf83250ada18e403981d902f208dc130801f027e04e444280c2819b01cc0918878809f03ec407804f01f604142ac88bd118e075c6e2404f81f6203c0b380c1009e045406681a1034a0cd423680fb07422dcc07041a5818204541b9839d08d9068608a813d067a1132066c07301f604140664167822a013c03980a501ca03cc686807681e704546368d0681cb065409e80f8819b191431a81a0814b045400780c70a95013e03980fb020a156408a83ff08d6101420588cd014a069403d804f0aee069a027c8cd009e201445c88bb01ca16fc0aa8ae5019a2baa027c04f11aa0a2445a404f919a11ec71587410dea18cc0b3809b01e606041828c4d03ba0984027841a814b03ec20288cd00e61564423880f118e068423e80a50a5207f20d2c1a506660414039840b036d069603980fb020a069409481cb0aee19120e5c405119a069e40788bd113e0bcc34541a5834a102c0398105034e06de1128644834b101403980fb027a021422881b70d9a068640788d707ba2eea039c0fb01c601cc46c80730396038c0828b11136901ce03981cb020a15640b38cff01e61cec3a18b0b0ce605240d2812916fd01ce0e580e301f604142ac88bd1756120c03988c70f8a0b3c17981cf02521e9440a81a1119d072e07180fb020a15640e0c87b058233fc3a3866510b2393440741bb880a064a0d6c077022a069c0d68224836f13bc03c41a7875211ba061c0c3046201dc0d1c00f018e0f120cfc0b7011e2c2207ecaa5155603bc54d40d581aa2b2c564812d15a1035606a8ad701fa) (ReplayFast.packedGroup 6 0x5600480f5002a0d8401a4015801203d403b800d8036278a005c01f0ee6061a004c1af00163924004400b8016005400080098012002c006401596d21ca40da400b96d206bc19e85170a8e13d47284009835e1c4c0d7802700120e8c00a4009801202fc049400996d206bc01380090a0206d2004cbff0016005c19c8115064600245c04015802a2aca001c373000500564f380ed1555003e0088085001d00460ab802c801f00b41e580110066003c0058083002a0cec0f34033804e0344008802d027a0414000829f072a04fc55985970b2a032c55a8ab709f2153c28d8b1f061a11ac1ce8146801f00b41e58011006600d400740338022021c03081e6801f004401683cb06e2000409e877d16b209f4007402d817e2aaa008c105007e00e40168011007500b601c8435067e04fc09e8a51072a2aac28a80c70066188c0548619035e072453e8e3b005a01d4554802d048a01d43508a8c80730dbc555803d007100461e58010807b0f2c01e801186da004201ec105007a00fe000829e807b038401d8367010a2a6c1c4813d14d20e540748c0b01b62ae201dc3cb067a03f201cc13f14a100d603b837100022d64078403386de0e3a018c4c70fb500be68683248033032c1cf4015800201da008c1571555003605f807680130e041c1801f066e0062003c395053d000e08e800313de03bc4f94003823a04dc0a98ac8800304fc09e800d0006009c0cc8451032a00042058015000e00241b58011008200945408a9104e629542658c1704ea00b41338e7903c206f47128ae2804b309462880af033500260038015000604f4006802700f6132c5484007802a000c09e800d004e06640568039027e03ec0038a4f001236ac626858b04c2299454a8a2d14f603a40b1802d048a13940df869f102200d443f4009827a000c0068027033202b400a800706d6010454b8a950b2e2a4a003c13d001a000c0138195081611440cc80ad000200e409f843518aa017c2658c1704ea021c00c82671cf207840448e2504c2001c5388a59150a015c0748008800f001c5268a5f037e091c47140078a0e001c5308a77005a06f2003c057000d00265f18163005a002200ac00d000604f409f80150049009e01c806106c2021a012c039022a10d40128087007e0184056858b14da295456e8b4d15c500961b0827314da0d8c52a4015800604f41938199015a0054538802506d60104537859714e50096538812d017e29ba00ac003027a0c9c0cc80ad0a2201640c68039001a04fc07d843504d200540b4807b1b5631340138cfb004a06c4542402788fe2204511401584d2063436d86dd0d021a9408b819101d211fa001c0bf00062a6c09e813f01f610d40208015006200cc5738a9314ae29bc364802709ce015448d8303005d00ce01880150082000c54d813d027e10d401d803d0066297453a8af700aa139c1c6802f805e03a45f38170807700540208003007600f654b8593153100ee00a813d006609a453a4033802a010407d83c10066246c1da8303019900ce1de833d007900c600a8003153604fc006813d01f610d45968027027603bc01883c115e20cf4570403194820cf451d402795262ba452b8a6f0d9228f402a850d01d208340b28116802b003409e8115002a0cf428984510062189401d401581a2005409e80270006003401980e104fa0e9c364899a806700cc5a08b3917c200c2019c11508d615545b2844c804f010409e80c102de0ed46618033004d00f651e8a430b2e290200ac05d01c603ec08281c10df62aaa001c13f001a04f4082805f099601ec09780830022000c05f803106ce06ec08a80150092181c07f80e30c522cfc2f84015983e1c3410b821b008206ec5a08b3f026219145fc8015059a0582018c07b1cf2303c1b84003827e04f400684cb025e01ec008808904ce2a6c21a800314ba29d401780e900620d942288ae10a46015c01e4031886a01045748af709ce0e340b886cf0cfa045c02b8ae106ce024a001c13d001a132c03d800306ce0d940208ab10b2a164c5774003827a0034265813f025e01ec0088a9b037610d422881951cf217d460b852304ea18241ff800314d1001e074853302d1000e0f080890006015c552400384ce00f452a850b02d21b6436d86d10d361a0408b8007000603ac0218a4d09da00c40ba838908f2011c52f841d17f21bc427b870103c6296a023ca4d0b6a091c130817703d202dc02d8a02808730bc05f8370807b00bc07481170cfe1a0433c86510db60ec425f816302d22a040e28ae2806710fc28e811519ce161a013c0410066003409e8451032a213c3f1808706e218946074025837233ea00ac0b3016e02440b7400d801a02fc00a400d817e01f4006808500f6020409e813f01f604140388041004a06642288195000202b41918c4d0b1611cc00c8261013602bc0ce8b3f01c600f4013810301ee2162013c97f0d8e19cc0734025810a01f4040813d027e2dc403680b8802b01040068085027a045442780f308990036006808507ed003609f80850102014403d807d035e04f407d8105004e009400a804700862a1c006801901122b2c52b8a6f01d2029c462898f0d920444758818f1505010e0dd8a57026a010c1134047810a05540124043851e163a012c13f010a0204028886b00de04fc0dd80251595009e071813f010a))) (q (ReplayFast.packedGroup 5 0x434585872302a2166440d80230241000607d886f000600441758009002e20ac015887b0002038c43c895d02421b14006807b0252193c0028c27002a206a00bc80f00220bac0048003002e038c16688790002136c41b85fb0bc60434144828f028221340c48840802f203c008800790f61d94014400380220bac07d800910e2203c43784db106e17ec5c685e3109a04340038765002208cc61c80231036000c01485a710f62c6c05a401580462102008c10510b1003e0a1887a8017065c005400d90560ac417580fb0012002e17686c316160ff2004c80f05aa2162003c84112fe11940718878800b03d400184c7035e00c407c817b062600140da80c102da2d6404c8972800b000c26381af02f600c400680f88007002400880f5000a003c0014005800e004400a81af184a011428080f501f604140048017001e03e400282e901ea0364005865f0a3209f408d81250ff1001600880f5001206bc00a8501002e003c07c8b01008a0364002800b0466197c75b4005802e06bc00880f5000a003c0d94017802203d40048017001e03e200bc015035e2c046128b1b008a140400880f5020a00241b68017038e06ca00bc017053e185c1ca401780421142003c011061e00540d78c25008a140407a80fb020a00245be80d703b6003c07c8017004a2cac00c821f0016197c1d480068033042c0a04017802203d407d80d7002a06bc6128b0116fa047c0078065001203e446785770a2614d458a8b46802b003c0048015003e005c00184f3035e2f947284017802a06bc004801f000613cc010801b062600dc29a885b1ca200743ae80171a0a02ec10e821b004e39cc2198e790031009e69680af0192043c0344019820a0a7c00f81af002a006c42d8e510012000c2798037062614d4010801d002e02ec10d821d0eba0e546c0811b0822006200ec105035e0fd46c98006802f06bc004800309e600843ae8c430082032c0178411003a005c064843280370054004801f000613cc0d7801a803f0054004801f01ea07aa00fc1af01ea13cc00dc5470a32394200ac009001e0132004c01f002a14940d78033004e002400d802d0369007e0048033062206bc013801b005a005407a80c1003e0e040da8035076d00ce0d78009003600b400a80330a4a0bf2019c009003606bc01680f500ee00046a9402d8a2e0d7c09581330702216c606401b805a005400d84c8805b0414004835f0a2e005407a80c1005a007c2588033006b01045ac402d8a7613c4277802d00670cf4728402d835e19b43228531181e03ec0c2401b80022d6417e4015835e002400a80f50182145c1af84f5003e0e0425886590301) (q (ReplayFast.packedGroup 2 0x20342b080090f89000e07d800305d60024000886b03e620ac0028289051e21340098840800b000443584810e9a21ea001c2b30015000607d801105d6000442080090006038c08c40038502003c4264001901e00440038011101e0bac00084db106e127c00480950bce34a443c882b0ab2257404686c30d8e) (ReplayFast.packedGroup 0 0x17e2aac1ee8011000621e407180fb00020bac4358481000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20521 : (runProg 6 (evenMask 217) (s20521,get4 s20521 0) p20521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h63 h64 h72 h76 h80 h88 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u61 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s20521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4770 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),Z6909,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2084 45),Z3029⟩,⟨⟨(R u76 Z181 76),Z5196,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z1414 28),(R (R Z7532 u44 44) u108 108),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u45 (R u14 Z2338 14) 45),Z3427⟩,⟨⟨(R u76 Z489 76),Z5429,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2558 113),Z3741⟩,⟨⟨Z924,Z5644,Z924,Z924⟩,(R u109 Z1905 109),(R u56 (R u39 Z2793 39) 56),Z4266⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4801 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z7045,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2171,(R u128 Z3079 128)⟩,⟨⟨(R u14 Z258 14),Z5230,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1484 93),(R (R Z7648 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2409 109),Z3498⟩,⟨⟨(R u76 Z544 76),(R (R Z5463 u63 63) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1761,(R u113 Z2615 113),Z3827⟩,⟨⟨Z980,Z5718,Z980,Z980⟩,Z1960,Z2893,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R (R Z7152 u44 44) u108 108),Z1307,Z1307⟩,Z2230,(R u128 Z3306 128)⟩,⟨⟨(R u39 Z307 39),(R (R Z5276 u63 63) u127 127),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7675 u24 24) u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2505 49),Z3613⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5529,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R Z1817 u103 103),Z2674,Z3876⟩,⟨⟨Z1005,(R (R Z5806 u63 63) u127 127),Z1005,Z1005⟩,(R u39 Z1987 39),Z2959,Z4488⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1357 u92 92),(R (R Z7313 u44 44) u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2313 109),Z3335⟩,⟨⟨Z366,(R (R Z5339 u63 63) u127 127),Z366,Z366⟩,⟨(R u93 Z1582 93),(R (R Z7778 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2523 49),Z3671⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5584,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,Z1848,(R u56 Z2748 56),(R Z4041 u72 72)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u56 Z2042 56),Z2988,(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),Z6963,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2116 109),Z3041⟩,⟨⟨Z194,(R (R Z5207 u63 63) u127 127),Z194,Z194⟩,⟨(R u28 Z1420 28),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u109 Z2358 109),Z3455⟩,⟨⟨(R u76 Z501 76),Z5438,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1735,(R u49 Z2579 49),Z3761⟩,⟨⟨Z933,Z5660,Z933,Z933⟩,Z1924,(R (R Z2836 u103 103) u120 120),Z4306⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4811 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),(R (R Z7095 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2183 u108 108),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u14 Z264 14),Z5240,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1490 93),(R (R Z7657 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2457 u16 16) u44 44),Z3527⟩,⟨⟨(R u76 Z548 76),(R (R Z5480 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u39 Z1770 39),Z2628,Z3833⟩,⟨⟨Z985,Z5733,Z985,Z985⟩,Z1966,(R u113 Z2927 113),(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4846 u72 72),Z88,Z88⟩,⟨(R u28 Z1323 28),(R (R Z7156 u44 44) u108 108),(R u28 Z1323 28),(R u28 Z1323 28)⟩,Z2235,(R u128 (R (R Z3315 u120 120) u127 127) 128)⟩,⟨⟨(R u39 Z315 39),Z5295,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1531 93),(R (R Z7734 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113),Z3618⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5541 u63 63) u127 127),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1822,(R Z2679 u120 120),Z3881⟩,⟨⟨Z1025,Z5838,Z1025,Z1025⟩,(R u39 Z2002 39),Z2968,Z4546⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4874 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1368 28),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u109 Z2319 109),Z3352⟩,⟨⟨(R u1 Z408 1),Z5373,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1604 u127 127),(R (R Z7799 u44 44) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2530 49),Z3679⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5597 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1856,Z2759,(R (R (R Z4047 u63 63) u72 72) u127 127)⟩,⟨⟨Z1095,(R (R Z6823 u24 24) u88 88),Z1095,Z1095⟩,(R u56 Z2046 56),Z2993,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4786 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1172 u24 24),(R (R Z6994 u44 44) u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2133,(R Z3048 u127 127)⟩,⟨⟨(R u65 Z227 65),Z5212,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1428 28),(R (R Z7598 u44 44) u108 108),(R u28 Z1428 28),(R u28 Z1428 28)⟩,(R Z2381 u78 78),Z3462⟩,⟨⟨Z529,Z5449,Z529,Z529⟩,Z1750,(R u49 Z2591 49),Z3765⟩,⟨⟨Z960,(R (R Z5679 u63 63) u127 127),Z960,Z960⟩,Z1940,(R u56 Z2841 56),Z4322⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4819 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1273 29),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u29 Z1273 29),(R u29 Z1273 29)⟩,Z2187,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z292,Z5247,Z292,Z292⟩,⟨(R u29 Z1502 29),(R (R Z7663 u24 24) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3542⟩,⟨⟨Z555,Z5500,Z555,Z555⟩,Z1789,(R u56 Z2647 56),Z3847⟩,⟨⟨(R u28 Z991 28),(R (R Z5746 u63 63) u127 127),(R u28 Z991 28),(R u28 Z991 28)⟩,Z1971,(R u113 Z2939 113),Z4442⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4850 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),Z1342,Z1342⟩,(R Z2239 u108 108),Z3319⟩,⟨⟨(R Z347 u72 72),Z5305,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1554 29),(R (R Z7748 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2513 113),Z3633⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5567,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1830,(R u113 Z2713 113),(R Z3998 u72 72)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5852 u63 63) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u39 Z2034 39),Z2978,Z4556⟩⟩,⟨⟨⟨Z141,(R (R (R Z4893 u63 63) u72 72) u127 127),Z141,Z141⟩,⟨Z1401,(R (R Z7377 u44 44) u108 108),Z1401,Z1401⟩,(R u45 Z2330 45),Z3393⟩,⟨⟨(R Z455 u77 77),Z5403,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z7819 u44 44) u108 108),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R u113 Z2550 113),Z3707⟩,⟨⟨Z883,Z5605,Z883,Z883⟩,(R Z1865 u108 108),Z2777,Z4236⟩,⟨⟨(R Z1118 u24 24),Z6848,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u56 Z2050 56),Z2997,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4794 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1191,Z7014,Z1191,Z1191⟩,Z2156,Z3052⟩,⟨⟨(R Z244 u77 77),Z5217,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1468 29),(R (R Z7614 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2386 45),Z3488⟩,⟨⟨(R u76 Z539 76),Z5458,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1755,(R u113 Z2605 113),Z3794⟩,⟨⟨Z969,(R (R Z5701 u63 63) u127 127),Z969,Z969⟩,Z1948,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4344⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4827 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),Z7133,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2210 u44 44),(R u128 Z3199 128)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5265,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u80 Z2476 80),Z3582⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5508 u63 63) u127 127),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R Z1812 u103 103),Z2664,Z3868⟩,⟨⟨(R u28 Z998 28),(R (R Z5782 u63 63) u127 127),(R u28 Z998 28),(R u28 Z998 28)⟩,Z1975,Z2949,Z4462⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,(R (R Z7272 u44 44) u108 108),Z1353,Z1353⟩,(R u45 Z2299 45),Z3326⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5312 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1565 29),Z7770,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2518 113),Z3644⟩,⟨⟨(R Z776 u77 77),Z5572,(R Z776 u77 77),(R Z776 u77 77)⟩,(R Z1839 u44 44),Z2734,(R Z4016 u72 72)⟩,⟨⟨Z1065,(R (R Z5868 u63 63) u127 127),Z1065,Z1065⟩,(R u56 (R u39 Z2038 39) 56),Z2984,Z4602⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4902 u63 63) u72 72) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1408 u92 92),(R (R Z7489 u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2334 45),Z3413⟩,⟨⟨(R u14 Z476 14),Z5419,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7830 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2554 113),Z3716⟩,⟨⟨Z920,(R (R Z5624 u63 63) u127 127),Z920,Z920⟩,(R Z1870 u108 108),(R Z2781 u120 120),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z1128,Z6858,Z1128,Z1128⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3003,(R (R Z4730 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4772 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1144 u88 88),(R (R Z6910 u44 44) u108 108),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2089 45),Z3033⟩,⟨⟨(R u76 Z182 76),Z5197,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u28 Z1415 28),(R (R Z7539 u44 44) u108 108),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u45 (R u14 Z2339 14) 45),Z3451⟩,⟨⟨Z495,(R (R Z5430 u63 63) u127 127),Z495,Z495⟩,(R u113 (R u65 Z1705 65) 113),Z2575,Z3756⟩,⟨⟨Z926,(R (R Z5646 u63 63) u127 127),Z926,Z926⟩,(R u109 Z1906 109),(R u56 Z2794 56),Z4270⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4802 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u88 88),(R (R Z7046 u44 44) u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2179,Z3080⟩,⟨⟨(R u14 Z261 14),Z5232,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1485 93),(R (R Z7652 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2421 109),Z3503⟩,⟨⟨(R u76 Z545 76),(R (R Z5472 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1762,(R u113 Z2616 113),Z3829⟩,⟨⟨Z981,Z5719,Z981,Z981⟩,Z1962,(R u49 Z2902 49),Z4396⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4842 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1315,(R (R Z7153 u44 44) u108 108),Z1315,Z1315⟩,Z2231,(R u128 (R (R Z3311 u120 120) u127 127) 128)⟩,⟨⟨Z308,Z5278,Z308,Z308⟩,⟨(R u93 Z1527 93),(R (R Z7678 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2506 113),Z3614⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5530,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z1818,(R Z2675 u120 120),Z3877⟩,⟨⟨(R u28 Z1009 28),(R (R Z5810 u63 63) u127 127),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u39 Z1989 39),Z2962,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4869 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,(R (R Z7320 u24 24) u88 88),Z1358,Z1358⟩,(R u109 Z2314 109),Z3337⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5349,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),(R (R Z7779 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2525 49),Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5585 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1850,(R u56 Z2749 56),(R Z4042 u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6806 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2043,Z2989,(R (R Z4620 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4781 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z6974 u24 24) u88 88),Z1148,Z1148⟩,(R u109 Z2121 109),Z3045⟩,⟨⟨(R u1 Z195 1),Z5208,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1422 28),(R (R Z7572 u24 24) u88 88),(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u109 Z2360 109),Z3456⟩,⟨⟨(R Z510 u78 78),Z5441,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1736,(R u49 Z2587 49),Z3762⟩,⟨⟨Z934,(R (R Z5662 u63 63) u127 127),Z934,Z934⟩,Z1931,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,Z7099,Z1200,Z1200⟩,(R Z2184 u108 108),Z3158⟩,⟨⟨(R u14 Z267 14),Z5244,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3528⟩,⟨⟨Z550,Z5489,Z550,Z550⟩,(R u39 Z1782 39),(R u56 Z2633 56),Z3835⟩,⟨⟨Z986,(R (R Z5737 u63 63) u127 127),Z986,Z986⟩,Z1967,(R u113 Z2928 113),Z4422⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4847 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,Z7205,Z1327,Z1327⟩,(R Z2236 u108 108),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨(R u39 Z320 39),Z5296,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1533 93),(R (R Z7741 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2510 113),Z3619⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5548,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z1824,(R Z2680 u120 120),Z3946⟩,⟨⟨Z1031,(R (R Z5842 u63 63) u127 127),Z1031,Z1031⟩,Z2030,Z2970,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1369 28),(R (R Z7341 u24 24) u88 88),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u109 Z2322 109),Z3357⟩,⟨⟨(R u1 Z420 1),Z5377,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1606,(R (R Z7800 u44 44) u108 108),Z1606,Z1606⟩,(R u49 Z2531 49),Z3680⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5599,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1857,Z2768,(R (R (R Z4048 u63 63) u72 72) u127 127)⟩,⟨⟨Z1105,(R (R Z6825 u24 24) u88 88),Z1105,Z1105⟩,(R u56 Z2047 56),Z2994,(R (R Z4672 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4787 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1173 u24 24),(R (R Z7002 u44 44) u108 108),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2136,Z3049⟩,⟨⟨(R u65 Z232 65),Z5213,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1431 28),(R (R Z7605 u44 44) u108 108),(R u28 Z1431 28),(R u28 Z1431 28)⟩,Z2382,Z3463⟩,⟨⟨Z531,Z5452,Z531,Z531⟩,Z1751,(R u113 Z2602 113),Z3767⟩,⟨⟨Z962,(R (R Z5692 u63 63) u127 127),Z962,Z962⟩,Z1943,(R u56 Z2843 56),Z4326⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4823 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1281 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2188 u108 108),(R Z3183 u61 61)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5255,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u128 Z2469 128),Z3543⟩,⟨⟨Z557,Z5501,Z557,Z557⟩,Z1799,Z2652,Z3848⟩,⟨⟨Z992,(R (R Z5751 u63 63) u127 127),Z992,Z992⟩,Z1972,(R Z2942 u125 125),Z4444⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4852 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1343,Z7257,Z1343,Z1343⟩,(R Z2240 u108 108),Z3320⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5306 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1555 29),(R (R Z7749 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2514 113),Z3637⟩,⟨⟨(R u80 Z755 80),Z5569,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1831,(R u113 Z2714 113),(R Z4002 u72 72)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5856 u63 63) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u39 Z2035 39),Z2979,Z4564⟩⟩,⟨⟨⟨Z147,(R Z4895 u72 72),Z147,Z147⟩,⟨Z1403,(R (R Z7378 u44 44) u108 108),Z1403,Z1403⟩,(R u45 Z2331 45),Z3395⟩,⟨⟨Z459,(R (R Z5411 u63 63) u127 127),Z459,Z459⟩,⟨Z1659,(R (R Z7820 u44 44) u108 108),Z1659,Z1659⟩,(R u113 Z2551 113),Z3708⟩,⟨⟨Z894,Z5606,Z894,Z894⟩,(R Z1866 u108 108),Z2778,Z4242⟩,⟨⟨(R Z1119 u24 24),(R (R Z6849 u44 44) u108 108),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2067,Z2998,(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1192,(R (R Z7016 u44 44) u108 108),Z1192,Z1192⟩,(R Z2157 u44 44),(R u28 Z3056 28)⟩,⟨⟨Z247,Z5219,Z247,Z247⟩,⟨(R u29 Z1470 29),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3489⟩,⟨⟨(R u76 Z541 76),Z5459,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1756,(R u113 Z2612 113),Z3799⟩,⟨⟨Z970,(R (R Z5706 u63 63) u127 127),Z970,Z970⟩,Z1951,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4360⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4829 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),(R (R Z7138 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2211 u44 44),(R Z3209 u125 125)⟩,⟨⟨Z300,Z5266,Z300,Z300⟩,⟨(R u29 Z1507 29),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u128 (R u80 Z2477 80) 128),Z3589⟩,⟨⟨(R u76 Z593 76),Z5519,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1813 u103 103),Z2668,Z3873⟩,⟨⟨Z999,Z5797,Z999,Z999⟩,Z1976,Z2952,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4859 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1354 u92 92),(R (R Z7273 u44 44) u108 108),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2303 45),Z3327⟩,⟨⟨Z354,(R (R Z5326 u63 63) u127 127),Z354,Z354⟩,⟨(R u29 Z1567 29),Z7773,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2519 113),Z3647⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5576 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R Z1844 u44 44),(R u56 Z2736 56),(R Z4024 u72 72)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z2039 39),Z2985,Z4604⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4903 u63 63) u72 72) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1409 u92 92),(R (R Z7494 u44 44) u108 108),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2335 45),Z3417⟩,⟨⟨(R u14 Z478 14),Z5424,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2555 113),Z3719⟩,⟨⟨Z921,(R (R Z5637 u63 63) u127 127),Z921,Z921⟩,Z1871,(R Z2782 u120 120),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z1139,Z6859,Z1139,Z1139⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3009,(R (R Z4732 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4773 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1145 u88 88),(R (R Z6947 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2110 109),Z3034⟩,⟨⟨(R u76 Z187 76),Z5203,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 Z1417 28),(R (R Z7546 u44 44) u108 108),(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R u109 Z2356 109),Z3452⟩,⟨⟨(R u76 Z499 76),Z5432,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1712,(R u49 Z2576 49),Z3758⟩,⟨⟨Z927,(R (R Z5651 u63 63) u127 127),Z927,Z927⟩,(R u109 Z1917 109),(R u56 (R u39 Z2797 39) 56),Z4288⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4806 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),(R (R Z7056 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2180,(R u128 Z3083 128)⟩,⟨⟨(R u14 Z262 14),Z5233,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1486 93),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2435,Z3506⟩,⟨⟨(R u76 Z546 76),Z5476,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1763,(R u113 Z2617 113),Z3830⟩,⟨⟨Z983,(R (R Z5724 u63 63) u127 127),Z983,Z983⟩,Z1963,(R Z2916 u61 61),Z4412⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4843 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1321 28),(R (R Z7154 u44 44) u108 108),(R u28 Z1321 28),(R u28 Z1321 28)⟩,Z2232,(R u128 (R (R Z3312 u120 120) u127 127) 128)⟩,⟨⟨(R u39 Z309 39),Z5282,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1528 93),(R (R Z7682 u24 24) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2507 113),Z3615⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5531 u63 63) u127 127),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z1819,(R Z2676 u120 120),Z3878⟩,⟨⟨Z1018,(R (R Z5815 u63 63) u127 127),Z1018,Z1018⟩,(R u39 Z1999 39),Z2963,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4871 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1359 u92 92),(R (R Z7325 u44 44) u108 108),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2315 109),Z3339⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5358,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1591 93),(R (R Z7797 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2526 49),Z3675⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5586 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1851,(R u56 Z2750 56),(R (R (R Z4045 u63 63) u72 72) u127 127)⟩,⟨⟨(R u93 Z1088 93),(R (R Z6821 u24 24) u88 88),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u56 Z2044 56),Z2990,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4782 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z1167,Z1167⟩,(R u109 Z2122 109),(R Z3046 u127 127)⟩,⟨⟨(R u65 Z221 65),Z5209,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1424 28),(R (R Z7575 u24 24) u88 88),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u109 Z2361 109),Z3458⟩,⟨⟨Z512,(R (R Z5442 u63 63) u127 127),Z512,Z512⟩,Z1737,(R u49 Z2588 49),Z3763⟩,⟨⟨Z936,Z5673,Z936,Z936⟩,Z1936,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4813 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R (R Z7100 u44 44) u108 108),Z1254,Z1254⟩,(R Z2185 u108 108),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z270,Z5245,Z270,Z270⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7661 u24 24) u88 88),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R (R Z2459 u16 16) u64 64),Z3531⟩,⟨⟨Z551,(R (R Z5493 u63 63) u127 127),Z551,Z551⟩,(R u39 Z1783 39),(R u56 Z2645 56),Z3840⟩,⟨⟨Z988,(R (R Z5742 u63 63) u127 127),Z988,Z988⟩,Z1968,(R u113 Z2933 113),Z4425⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1332,(R (R Z7208 u44 44) u108 108),Z1332,Z1332⟩,(R Z2237 u108 108),Z3317⟩,⟨⟨Z340,(R (R Z5297 u63 63) u127 127),Z340,Z340⟩,⟨(R u93 Z1535 93),Z7742,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2511 113),Z3620⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5556,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1825,(R u49 Z2682 49),(R Z3986 u72 72)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5845,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u39 Z2032 39),Z2975,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4887 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1370 28),(R (R Z7363 u44 44) u108 108),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3372⟩,⟨⟨(R u65 Z440 65),(R (R Z5389 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7801 u44 44) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5602,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1860,Z2769,Z4190⟩,⟨⟨(R Z1116 u24 24),Z6840,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2048,Z2995,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4789 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R (R Z7009 u44 44) u108 108),Z1186,Z1186⟩,Z2145,(R Z3050 u127 127)⟩,⟨⟨(R u65 Z233 65),Z5215,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R (R Z7612 u44 44) u108 108),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,(R u45 Z2383 45),Z3464⟩,⟨⟨Z532,(R (R Z5453 u63 63) u127 127),Z532,Z532⟩,Z1752,(R u113 Z2603 113),Z3773⟩,⟨⟨Z967,(R (R Z5697 u63 63) u127 127),Z967,Z967⟩,Z1945,(R u56 Z2846 56),Z4332⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4824 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),(R (R Z7114 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2189,(R u128 Z3195 128)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5256,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1504 29),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u80 Z2470 80),Z3566⟩,⟨⟨Z558,(R (R Z5502 u63 63) u127 127),Z558,Z558⟩,Z1800,Z2662,Z3861⟩,⟨⟨Z993,(R (R Z5752 u63 63) u127 127),Z993,Z993⟩,Z1973,Z2946,Z4452⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4856 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1350,(R (R Z7258 u44 44) u108 108),Z1350,Z1350⟩,(R u45 Z2297 45),Z3323⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5310,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1556 29),(R (R Z7750 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2515 113),Z3639⟩,⟨⟨(R u80 Z758 80),Z5570,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1834,(R u113 Z2719 113),(R Z4006 u72 72)⟩,⟨⟨Z1042,(R (R Z5862 u63 63) u127 127),Z1042,Z1042⟩,(R u56 (R u39 Z2036 39) 56),Z2982,Z4572⟩⟩,⟨⟨⟨Z148,(R (R (R Z4897 u63 63) u72 72) u127 127),Z148,Z148⟩,⟨Z1404,(R (R Z7379 u44 44) u108 108),Z1404,Z1404⟩,(R u45 Z2332 45),Z3399⟩,⟨⟨(R u14 Z465 14),(R (R Z5416 u63 63) u127 127),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7821 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2552 113),Z3710⟩,⟨⟨Z907,(R (R Z5607 u63 63) u127 127),Z907,Z907⟩,(R Z1868 u108 108),Z2779,Z4246⟩,⟨⟨(R Z1121 u24 24),(R (R Z6856 u44 44) u108 108),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R (R Z2078 u72 72) u103 103),Z2999,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4799 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z7017 u44 44) u108 108),Z1193,Z1193⟩,(R Z2159 u44 44),(R u28 Z3061 28)⟩,⟨⟨(R u14 Z249 14),Z5220,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1474 29),(R (R Z7646 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2395 45),Z3493⟩,⟨⟨(R u76 Z542 76),Z5461,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1759,(R u113 Z2613 113),Z3811⟩,⟨⟨Z971,(R (R Z5707 u63 63) u127 127),Z971,Z971⟩,Z1956,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4364⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4831 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),(R (R Z7145 u44 44) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2212 u44 44),(R u128 Z3302 128)⟩,⟨⟨Z302,(R (R Z5267 u63 63) u127 127),Z302,Z302⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7673 u24 24) u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u128 (R u80 Z2481 80) 128),Z3591⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5520 u63 63) u127 127),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R Z1814 u103 103),Z2669,Z3874⟩,⟨⟨(R u28 Z1003 28),(R (R Z5801 u63 63) u127 127),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u39 Z1983 39),Z2953,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4863 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1355 u92 92),(R (R Z7274 u44 44) u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 Z2306 45),Z3331⟩,⟨⟨Z357,Z5335,Z357,Z357⟩,⟨(R u93 Z1580 93),(R (R Z7776 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2520 113),Z3651⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5579,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1845,(R u56 Z2738 56),(R Z4032 u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6723,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u56 (R u39 Z2040 39) 56),Z2986,Z4612⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5194,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1410 u92 92),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 (R u14 Z2336 14) 45),Z3422⟩,⟨⟨(R Z483 u12 12),Z5426,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2556 113),Z3733⟩,⟨⟨Z922,Z5638,Z922,Z922⟩,(R u45 (R u39 Z1873 39) 45),(R Z2783 u120 120),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z1140,(R (R Z6863 u44 44) u108 108),Z1140,Z1140⟩,(R (R Z2082 u72 72) u120 120),Z3019,(R Z4768 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4775 u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1146,(R (R Z6959 u24 24) u88 88),Z1146,Z1146⟩,(R u109 Z2115 109),Z3035⟩,⟨⟨(R Z190 u72 72),Z5205,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u28 Z1418 28),(R (R Z7570 u24 24) u88 88),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u109 Z2357 109),Z3454⟩,⟨⟨(R u76 Z500 76),Z5434,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1723,(R u49 Z2578 49),Z3759⟩,⟨⟨Z932,(R (R Z5652 u63 63) u127 127),Z932,Z932⟩,(R Z1920 u103 103),(R (R (R Z2834 u103 103) u120 120) u127 127),Z4294⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4810 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),(R (R Z7083 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2182,(R u128 Z3089 128)⟩,⟨⟨Z263,(R (R Z5234 u63 63) u127 127),Z263,Z263⟩,⟨(R u93 Z1489 93),(R (R Z7656 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2456 u44 44) u64 64),Z3517⟩,⟨⟨(R u76 Z547 76),Z5478,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1765,Z2626,Z3831⟩,⟨⟨Z984,Z5732,Z984,Z984⟩,Z1964,(R u113 Z2921 113),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4844 u72 72),Z87,Z87⟩,⟨(R u28 Z1322 28),(R (R Z7155 u44 44) u108 108),(R u28 Z1322 28),(R u28 Z1322 28)⟩,Z2233,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R u39 Z310 39),(R (R Z5284 u63 63) u127 127),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1530 93),Z7733,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2508 113),Z3617⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5537,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z1821,(R Z2677 u120 120),Z3879⟩,⟨⟨Z1019,(R (R Z5816 u63 63) u127 127),Z1019,Z1019⟩,(R u39 Z2001 39),Z2965,Z4528⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4873 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R (R Z7335 u24 24) u88 88),Z1360,Z1360⟩,(R u109 Z2318 109),Z3341⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5372 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1593 93),(R (R Z7798 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2528 49),Z3677⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5589,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1854,Z2754,(R (R (R Z4046 u63 63) u72 72) u127 127)⟩,⟨⟨Z1091,(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),Z1091,Z1091⟩,Z2045,Z2991,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1171 u24 24),(R (R Z6976 u24 24) u88 88),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u109 Z2128 109),(R Z3047 u127 127)⟩,⟨⟨(R u65 Z226 65),Z5211,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1426 28),(R (R Z7576 u24 24) u88 88),(R u28 Z1426 28),(R u28 Z1426 28)⟩,(R u109 Z2363 109),Z3460⟩,⟨⟨Z524,Z5443,Z524,Z524⟩,Z1749,(R u49 Z2590 49),Z3764⟩,⟨⟨Z941,Z5677,Z941,Z941⟩,Z1937,(R (R Z2839 u103 103) u127 127),Z4313⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4814 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1267 29),(R (R Z7110 u24 24) u88 88),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2186 u108 108),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z283,(R (R Z5246 u63 63) u127 127),Z283,Z283⟩,⟨(R u29 Z1501 29),(R (R Z7662 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3536⟩,⟨⟨Z554,(R (R Z5498 u63 63) u127 127),Z554,Z554⟩,(R u39 Z1784 39),(R u56 Z2646 56),Z3843⟩,⟨⟨Z989,Z5745,Z989,Z989⟩,Z1969,(R u113 Z2934 113),Z4426⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4849 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R (R Z7220 u44 44) u108 108),Z1341,Z1341⟩,(R Z2238 u108 108),Z3318⟩,⟨⟨Z343,(R (R Z5302 u63 63) u127 127),Z343,Z343⟩,⟨Z1553,Z7743,Z1553,Z1553⟩,(R u113 Z2512 113),Z3632⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5558 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1828,(R u113 Z2708 113),(R Z3989 u72 72)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5846 u63 63) u127 127),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u56 (R u39 Z2033 39) 56),Z2976,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4888 u63 63) u72 72) u127 127),Z139,Z139⟩,⟨Z1400,(R (R Z7370 u44 44) u108 108),Z1400,Z1400⟩,Z2329,Z3392⟩,⟨⟨(R u65 Z441 65),(R (R Z5402 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z7818 u44 44) u108 108),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2549 113),Z3688⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5603,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1863,Z2770,Z4202⟩,⟨⟨(R Z1117 u24 24),(R (R Z6841 u44 44) u108 108),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u56 Z2049 56),Z2996,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4790 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,Z7013,Z1187,Z1187⟩,Z2146,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z239 65),Z5216,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 (R Z1439 u12 12) 28),(R (R Z7613 u44 44) u108 108),(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,(R u45 (R u39 Z2384 39) 45),Z3465⟩,⟨⟨(R Z536 u12 12),Z5455,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1753,(R u113 Z2604 113),Z3774⟩,⟨⟨Z968,Z5700,Z968,Z968⟩,Z1946,(R u56 Z2852 56),Z4336⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),(R (R Z7116 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2209,(R u128 Z3197 128)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5257 u63 63) u127 127),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u128 (R u80 Z2471 80) 128),Z3581⟩,⟨⟨Z564,(R (R Z5507 u63 63) u127 127),Z564,Z564⟩,Z1811,Z2663,Z3866⟩,⟨⟨(R u28 Z997 28),(R (R Z5760 u63 63) u127 127),(R u28 Z997 28),(R u28 Z997 28)⟩,Z1974,Z2947,Z4458⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4857 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1351,(R (R Z7265 u44 44) u108 108),Z1351,Z1351⟩,(R u45 Z2298 45),Z3325⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5311 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1564 29),(R (R Z7769 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2516 113),Z3641⟩,⟨⟨(R u80 Z759 80),(R (R Z5571 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,Z1837,(R Z2731 u125 125),(R Z4012 u72 72)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5867 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 Z2037 39),Z2983,Z4596⟩⟩,⟨⟨⟨Z160,(R Z4901 u72 72),Z160,Z160⟩,⟨(R Z1407 u92 92),(R (R Z7380 u44 44) u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 (R u14 Z2333 14) 45),Z3412⟩,⟨⟨(R u14 Z466 14),Z5418,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7823 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2553 113),Z3715⟩,⟨⟨Z908,Z5622,Z908,Z908⟩,(R Z1869 u108 108),Z2780,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z1127,Z6857,Z1127,Z1127⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3002,(R (R Z4726 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4800 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,(R (R Z7041 u24 24) u88 88),Z1194,Z1194⟩,Z2170,(R u28 Z3067 28)⟩,⟨⟨(R u14 Z255 14),(R (R Z5221 u63 63) u127 127),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7647 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 (R u39 Z2397 39) 45),Z3495⟩,⟨⟨(R u76 Z543 76),Z5462,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1760,(R u113 Z2614 113),Z3823⟩,⟨⟨Z979,(R (R Z5716 u63 63) u127 127),Z979,Z979⟩,Z1957,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4836 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,Z7148,Z1304,Z1304⟩,Z2229,(R u128 Z3303 128)⟩,⟨⟨Z305,Z5274,Z305,Z305⟩,⟨(R u29 Z1509 29),(R (R Z7674 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2498 49),Z3596⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5527,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1815,Z2670,Z3875⟩,⟨⟨(R u28 Z1004 28),Z5802,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u39 Z1984 39),Z2958,Z4470⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4866 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1356 u92 92),(R (R Z7275 u44 44) u108 108),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3333⟩,⟨⟨Z360,Z5338,Z360,Z360⟩,⟨(R u93 Z1581 93),(R (R Z7777 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2521 113),Z3656⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5580 u63 63) u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1847,(R u56 Z2747 56),(R Z4040 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2041,Z2987,Z4616⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5195,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1411 u92 92),(R (R Z7506 u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2337 45),Z3424⟩,⟨⟨(R u76 Z488 76),Z5428,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2557 113),Z3735⟩,⟨⟨Z923,(R (R Z5642 u63 63) u127 127),Z923,Z923⟩,(R u45 (R u39 Z1885 39) 45),Z2787,Z4254⟩,⟨⟨(R Z1142 u88 88),(R (R Z6889 u24 24) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2083,Z3028,(R Z4769 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20521 ok20521)
