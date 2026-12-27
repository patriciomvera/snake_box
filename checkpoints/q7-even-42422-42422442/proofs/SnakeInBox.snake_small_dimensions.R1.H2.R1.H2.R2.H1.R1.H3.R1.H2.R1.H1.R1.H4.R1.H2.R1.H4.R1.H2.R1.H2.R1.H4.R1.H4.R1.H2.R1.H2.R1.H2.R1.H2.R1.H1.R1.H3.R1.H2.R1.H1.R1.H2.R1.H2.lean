import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s12766 : Store4 := (node (node (node (node (node (lf 57349) (lf 105564794618000) (lf 15772246187) (lf 1130534362850115672)) (node (lf 7453250302387237781643) (lf 106115288703129) (lf 3260681) (lf 9076536755975767752724)) (node (lf 810733705035423890) (lf 1630343) (lf 3506559) (lf 9076626837863919976486)) (node (lf 6509797393) (lf 53332287348761) (lf 139650862661696) (lf 6509797393))) (node (node (lf 2483134469) (lf 11363464596172608667668) (lf 134706416615604) (lf 738665111048454152)) (node (lf 112710479093893) (lf 1466539) (lf 3408193) (lf 1153022669743390742)) (node (lf 819738705199775878) (lf 59928820162629) (lf 8265060158517142978576) (lf 9076861052532334362712)) (node (lf 100067236438150) (lf 1827027) (lf 1062934733338279944) (lf 100067236438150))) (node (node (lf 4764803079) (lf 65424767508503) (lf 974905) (lf 8707601870102859120652)) (node (lf 783705509597364358) (lf 12953559197) (lf 3375445) (lf 1098969579549671460)) (node (lf 1677893641) (lf 130856783495310) (lf 112160655638556) (lf 1677893641)) (node (lf 1053937981860438154) (lf 1827031) (lf 1130522263658627092) (lf 1053937981860438154))) (node (node (lf 13356032135) (lf 9076653869361651925142) (lf 9445881521099197104318) (lf 7305649321597894688782)) (node (lf 10134659219) (lf 1441187619047702584) (lf 3252619) (lf 1153029267752779812)) (node (lf 972878684850651272) (lf 1761367) (lf 1425454) (lf 972878684850651272)) (node (lf 1433647) (lf 1990891) (lf 972878684984377400) (lf 1433647)))) (node (node (node (lf 1161938600137375748) (lf 12886327440) (lf 130307833233580) (lf 138005085782124)) (node (lf 42334217707533) (lf 105565532881048) (lf 3162383) (lf 6125057705276382412822)) (node (lf 1237015) (lf 14564237449) (lf 7895909104260166680592) (lf 972878680488017976)) (node (lf 6510092313) (lf 15101272279) (lf 1753174) (lf 6510092313))) (node (node (lf 9463472261) (lf 103916265447573) (lf 2023543) (lf 140753864032264)) (node (lf 7527046280383705464964) (lf 9224227824150015983770) (lf 3195205) (lf 1153030366324899862)) (node (lf 963870386017198214) (lf 130305886871749) (lf 98966247473176) (lf 963870386017198214)) (node (lf 1035927981531652230) (lf 2056395) (lf 738675560435449868) (lf 1035927981531652230))) (node (node (lf 2617434119) (lf 105015777091751) (lf 2089211) (lf 1153011673955860492)) (node (lf 1140973577) (lf 1564735) (lf 3408215) (lf 7305739405685070168100)) (node (lf 101715094462613) (lf 1513262256791060496) (lf 139648446742556) (lf 101715094462613)) (node (lf 11068532865973856059404) (lf 6510288977) (lf 140747891458070) (lf 11068532865973856059404))) (node (node (lf 9739988966106397196292) (lf 466999) (lf 17249059008) (lf 1098968478561632270)) (node (lf 7748434236364146507923) (lf 141300197728441) (lf 3219847) (lf 9076689887159191650340)) (node (lf 1269899) (lf 135804250415255) (lf 117659824472116) (lf 1269899)) (node (lf 16040452267) (lf 16443547845) (lf 1062957274601717828) (lf 16040452267)))) (node (node (node (lf 1138823) (lf 12282405043) (lf 17114718439) (lf 140754334613612)) (node (lf 86321394720907) (lf 516139) (lf 3195173) (lf 738672807629848598)) (node (lf 84023517546404981246148614) (lf 14497136776) (lf 98965710602256) (lf 1153056756886061112)) (node (lf 98967590576260) (lf 123159866687640) (lf 123157516910646) (lf 98967590576260))) (node (node (lf 10000375941) (lf 134702591025301) (lf 69826975031351) (lf 9076473701182937939980)) (node (lf 1171471) (lf 4094074925) (lf 3162439) (lf 9076861016248450646038)) (node (lf 13745439023113) (lf 1062970472097464516) (lf 1245208) (lf 13745439023113)) (node (lf 319497) (lf 15101304989) (lf 1062934733606715404) (lf 319497))) (node (node (lf 10134560903) (lf 135802102669479) (lf 3113020) (lf 140753864065036)) (node (lf 5435957257) (lf 8523341879) (lf 3318163) (lf 1098979475154468900)) (node (lf 101715094446217) (lf 1513262256791060496) (lf 105564659515436) (lf 101715094446217)) (node (lf 12684992677) (lf 123709958095064) (lf 1062939682415673380) (lf 12684992677))) (node (node (lf 10268844169) (lf 466997) (lf 3187075) (lf 1153003977911222292)) (node (lf 86321931657363) (lf 1613893) (lf 3441021) (lf 1071946878650286116)) (node (lf 846763051944411276) (lf 9076770979996205891734) (lf 112162400469046) (lf 846763051944411276)) (node (lf 16040452239) (lf 16040911047) (lf 138001997496390) (lf 16040452239)))) (node (node (node (lf 872488965) (lf 16308953267) (lf 16443662547) (lf 1153002877594271752)) (node (lf 86321394720901) (lf 1564861) (lf 3424565) (lf 747680006884605974)) (node (lf 118207768879251) (lf 1663115) (lf 123154966773776) (lf 134154914824272)) (node (lf 1026919682631049348) (lf 1810643) (lf 828747552714588168) (lf 1026919682631049348))) (node (node (lf 13221798021) (lf 9002839869819446395028) (lf 1144050111280234678) (lf 7231862344203410636812)) (node (lf 9731956875) (lf 499757) (lf 3342663) (lf 7305658340891777351716)) (node (lf 3825410071) (lf 130856783528134) (lf 95667980976156) (lf 3825410071)) (node (lf 3154485291) (lf 8523604055) (lf 1062934733740933134) (lf 3154485291))) (node (node (lf 11208351879) (lf 135802505322663) (lf 141304358953199) (lf 9076473702282449567758)) (node (lf 9731940489) (lf 17114341567) (lf 3514795) (lf 882795692287361060)) (node (lf 828746454143238280) (lf 5973254165) (lf 139649520484396) (lf 828746454143238280)) (node (lf 15906349229) (lf 1892581) (lf 138005085208614) (lf 15906349229))) (node (node (lf 11476770955) (lf 466969) (lf 3350935) (lf 738671708118220820)) (node (lf 99516071190661) (lf 21878071302) (lf 3359103) (lf 1153040262869221412)) (node (lf 1946361873) (lf 6510288983) (lf 112163071557696) (lf 1946361873)) (node (lf 12953444525) (lf 15503777959) (lf 135250333057104) (lf 12953444525))))) (node (node (node (node (lf 90117) (lf 12886327468) (lf 7315497005) (lf 138005085618264)) (node (lf 1155085) (lf 105565532897460) (lf 3195149) (lf 1153011674492731412)) (node (lf 810731505810817156) (lf 14430036103) (lf 83572547584016) (lf 9076861025044543668262)) (node (lf 6510092317) (lf 5973401625) (lf 117661435084876) (lf 6510092317))) (node (node (lf 4630618117) (lf 101716973740197) (lf 16443654324) (lf 1098968478158979080)) (node (lf 112711552966797) (lf 1466523) (lf 3522881) (lf 9076680872263355498518)) (node (lf 963853893275631750) (lf 44535388872717) (lf 8265105194513416765456) (lf 140753864687704)) (node (lf 126456052433063) (lf 1827019) (lf 1130534357481406472) (lf 126456052433063))) (node (node (lf 1543626759) (lf 65424633159703) (lf 7986683961) (lf 8781388846397831544844)) (node (lf 1187857) (lf 12685058221) (lf 3391829) (lf 9076545771971115532324)) (node (lf 5972893705) (lf 1071978770662473870) (lf 117658213859356) (lf 5972893705)) (node (lf 1417261) (lf 17114587351) (lf 138005085061140) (lf 1417261))) (node (node (lf 1122313) (lf 1515577) (lf 9408965512754617893054) (lf 738668409583337486)) (node (lf 12013707411) (lf 141300197744825) (lf 3424633) (lf 891802891542118436)) (node (lf 237595) (lf 48934106488855) (lf 100067638165556) (lf 237595)) (node (lf 61026049777679) (lf 133056612319460) (lf 1130522266074546232) (lf 61026049777679)))) (node (node (node (lf 1106053) (lf 12886311056) (lf 130307833036972) (lf 1108015261108060268)) (node (lf 42334217805837) (lf 516157) (lf 3244303) (lf 6789140491931134230550)) (node (lf 47832447000599) (lf 14497136836) (lf 8264843985735028801552) (lf 134152767275064)) (node (lf 6510092305) (lf 123709622509721) (lf 139652339056726) (lf 6510092305))) (node (node (lf 10000343173) (lf 134702859493557) (lf 8523800663) (lf 6051171644292049518604)) (node (lf 7527046286980976582794) (lf 4362575917) (lf 3227973) (lf 1107967979624726550)) (node (lf 963870385950048390) (lf 130305886871693) (lf 105563317338136) (lf 963870385950048390)) (node (lf 2617548809) (lf 1663131) (lf 828747552983023628) (lf 2617548809))) (node (node (lf 4764917767) (lf 105015777091735) (lf 2056435) (lf 8707691942095406694412)) (node (lf 5435957263) (lf 4362592311) (lf 3490135) (lf 828752496758816804)) (node (lf 119307280507029) (lf 184723389906960) (lf 100066027552796) (lf 119307280507029)) (node (lf 11611234469) (lf 1585320401457315920) (lf 828752501791981604) (lf 11611234469))) (node (node (lf 84122371432583) (lf 3825655833) (lf 141304291655872) (lf 9076536752677232869390)) (node (lf 1220629) (lf 17248559293) (lf 3375485) (lf 1153030367264423972)) (node (lf 1286173) (lf 135804116066455) (lf 1474612) (lf 1286173)) (node (lf 12819226791) (lf 16443547813) (lf 1130534361507938372) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 17114718383) (lf 17181868059)) (node (lf 95117487743115) (lf 516123) (lf 3227941) (lf 7969732112650693017622)) (node (lf 10256777044238889312262) (lf 14497120392) (lf 100065222246416) (lf 9076861041537218084932)) (node (lf 125356406571173) (lf 778323) (lf 1130480481410842632) (lf 125356406571173))) (node (node (lf 11074117765) (lf 6936804533563976614036) (lf 140204310192311) (lf 1153003977374351372)) (node (lf 1215980696489771014) (lf 4094074909) (lf 3211591) (lf 1153051257046138902)) (node (lf 31337759301653) (lf 990904631520952460) (lf 7084360455804573614104) (lf 31337759301653)) (node (lf 466981) (lf 14832738461) (lf 1130534357749841932) (lf 466981))) (node (node (lf 11208302727) (lf 135802102669463) (lf 25502253116) (lf 6051198666989325418510)) (node (lf 79724190736521) (lf 8523341871) (lf 3375457) (lf 9076626836764408348708)) (node (lf 119307280490633) (lf 1728595) (lf 112161729380396) (lf 119307280490633)) (node (lf 11611185293) (lf 140752589668572) (lf 1107975678689460260) (lf 11611185293))) (node (node (lf 684626317392527492) (lf 3825639449) (lf 3219847) (lf 6125057704176870785044)) (node (lf 99516071190675) (lf 178125984538628) (lf 3473789) (lf 134151425097764)) (node (lf 990878240020267148) (lf 9076798002144061472918) (lf 117659958689846) (lf 990878240020267148)) (node (lf 96218744414351) (lf 16040911015) (lf 1130533262130511942) (lf 96218744414351)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 16443662515) (lf 6789077433839769534472)) (node (lf 95118293082253) (lf 1548467) (lf 3522869) (lf 9076545764274534137878)) (node (lf 100615582834823) (lf 1679437) (lf 1179664) (lf 1108004263508508752)) (node (lf 1368103) (lf 1810635) (lf 1130504670667014152) (lf 1368103))) (node (node (lf 1105927) (lf 9002857884217955877012) (lf 1112522164304265398) (lf 7305649320498383061004)) (node (lf 9731956871) (lf 499741) (lf 3178833) (lf 747687703466000420)) (node (lf 5972893719) (lf 122059348295822) (lf 98966515908636) (lf 5972893719)) (node (lf 11745468587) (lf 15101321431) (lf 1130534357884059662) (lf 11745468587))) (node (node (lf 13355835527) (lf 135801968320663) (lf 141304358887647) (lf 6125057700878335901710)) (node (lf 79724123619464) (lf 12819292335) (lf 3309933) (lf 7969876235535350530084)) (node (lf 972861642219094152) (lf 186922882973764) (lf 100067235512366) (lf 972861642219094152)) (node (lf 15906218125) (lf 1925349) (lf 1130511270958104632) (lf 15906218125))) (node (node (lf 13624254603) (lf 106115288719541) (lf 3449251) (lf 7969732111551181389844)) (node (lf 99516339626117) (lf 179226167271430) (lf 3383707) (lf 9076861023945032040484)) (node (lf 4362313753) (lf 729175) (lf 117660629778496) (lf 4362313753)) (node (lf 11745468561) (lf 7449976939) (lf 138005219033168) (lf 11745468561))))) (node (node (node (node (lf 155653) (lf 11678351504) (lf 1639370194860736556) (lf 1108004265991782488)) (node (lf 24740957921293) (lf 101717040857240) (lf 3244301) (lf 1098997066267033620)) (node (lf 810733704834072708) (lf 13356277897) (lf 85771570872336) (lf 1153051258119880742)) (node (lf 4362280977) (lf 794713) (lf 1671244) (lf 4362280977))) (node (node (lf 2483200005) (lf 134702591025331) (lf 134706416615604) (lf 1098969577670623240)) (node (lf 6346382602072256233604) (lf 2056371) (lf 3547567) (lf 1153029266813255702)) (node (lf 963870386017198226) (lf 59928820162573) (lf 85772107743256) (lf 1108019664590389356)) (node (lf 126455515504774) (lf 2056415) (lf 138005084962824) (lf 126455515504774))) (node (node (lf 2617368583) (lf 101717107957927) (lf 729145) (lf 1098968478427414540)) (node (lf 9346855575561) (lf 12685058205) (lf 3424597) (lf 1153012775078117412)) (node (lf 5973155865) (lf 53331750395921) (lf 123155772080156) (lf 5973155865)) (node (lf 11068316684945203691532) (lf 2089183) (lf 1107970730551590934) (lf 11068316684945203691532))) (node (node (lf 1140924421) (lf 3825655861) (lf 141304358772929) (lf 7969732108252646506510)) (node (lf 14161191059) (lf 17248559295) (lf 3449251) (lf 7969885242734605287460)) (node (lf 1286299) (lf 65426780905495) (lf 105565196386356) (lf 1286299)) (node (lf 11745452199) (lf 16443613413) (lf 138005085356088) (lf 11745452199)))) (node (node (node (lf 1138821) (lf 1466419) (lf 130307430383788) (lf 1130538762238869612)) (node (lf 80999653353768227677749252) (lf 499739) (lf 3277079) (lf 7231862349700968775702)) (node (lf 10256632912558071889926) (lf 118760544960648) (lf 94567664025616) (lf 1107986671322398776)) (node (lf 3557138469) (lf 14564384921) (lf 1835104) (lf 3557138469))) (node (node (lf 11074084997) (lf 101716973625493) (lf 8523800631) (lf 6051207673089068548108)) (node (lf 7527046286980775231620) (lf 4362575901) (lf 3293509) (lf 140747555340310)) (node (lf 1253401) (lf 130306960629957) (lf 117657945423896) (lf 1253401)) (node (lf 319525) (lf 9224371956932425629850) (lf 1130512367516958732) (lf 319525))) (node (node (lf 4765048839) (lf 135802505339063) (lf 2056427) (lf 8707836057283482812428)) (node (lf 44531361882121) (lf 4362592303) (lf 3359067) (lf 7969822192339821985828)) (node (lf 101715094462601) (lf 1513262256791060496) (lf 98967589650476) (lf 101715094462601)) (node (lf 11611234445) (lf 141302345490649) (lf 90170356006948) (lf 11611234445))) (node (node (lf 10268778631) (lf 4362543157) (lf 17248813248) (lf 1153011674090078222)) (node (lf 3556974613) (lf 17248559289) (lf 3391869) (lf 972867685371740196)) (node (lf 1946329101) (lf 9076798002144061571270) (lf 139650057355316) (lf 1946329101)) (node (lf 11745419407) (lf 15369543845) (lf 138005085454404) (lf 11745419407)))) (node (node (node (lf 1204363) (lf 16308936883) (lf 1144045712696983726) (lf 8707493781512778776584)) (node (lf 95118293049483) (lf 417835) (lf 3162407) (lf 9076536757075279380502)) (node (lf 10256777044238822162438) (lf 1679563) (lf 105562780467216) (lf 1098997069622476870)) (node (lf 125355869642884) (lf 1558297153620230170) (lf 1130481580922486792) (lf 125355869642884))) (node (node (lf 11074183301) (lf 9002857885867424759972) (lf 1144050111280365782) (lf 6125057699778824273932)) (node (lf 9961448974183116652550) (lf 499765) (lf 3227975) (lf 6789149506826970382372)) (node (lf 48929945346069) (lf 1062970472097464460) (lf 139648178307096) (lf 48929945346069)) (node (lf 303113) (lf 6510338135) (lf 1107970729880502284) (lf 303113))) (node (node (lf 13355786375) (lf 135801968418983) (lf 1720444884563509310) (lf 6051207674188580175886)) (node (lf 9731956877) (lf 12953575607) (lf 3408225) (lf 1153022670682914852)) (node (lf 119309428007061) (lf 712787) (lf 117659287601196) (lf 119309428007061)) (node (lf 15906218149) (lf 140752589668568) (lf 1130504672680280102) (lf 15906218149))) (node (node (lf 1006739467) (lf 532537) (lf 3252619) (lf 6789140490831622602772)) (node (lf 86321931657349) (lf 125358017388676) (lf 3506557) (lf 1107975676206120996)) (node (lf 990895282651873428) (lf 9076798001593970114710) (lf 1490998) (lf 990895282651873428)) (node (lf 131403384971407) (lf 16577781959) (lf 129752774836304) (lf 131403384971407)))) (node (node (node (lf 4630585349) (lf 11363464596172608782372) (lf 16577880275) (lf 9076473698983914684424)) (node (lf 112710479126669) (lf 1548459) (lf 3359035) (lf 1153012774138593302)) (node (lf 118207768879239) (lf 44535388921925) (lf 139647641436176) (lf 1108015258624950352)) (node (lf 3691372583) (lf 2056413) (lf 1130511267736879112) (lf 3691372583))) (node (node (lf 1543577607) (lf 9002857885867424645268) (lf 1144050110474928310) (lf 738667310071709708)) (node (lf 11745239183) (lf 12953559221) (lf 3211601) (lf 7969741127546529169444)) (node (lf 31337759301641) (lf 130855441318030) (lf 100066027552796) (lf 31337759301641)) (node (lf 11611234443) (lf 1843423) (lf 738675560972320788) (lf 11611234443))) (node (node (lf 11208417415) (lf 7010591510958326464662) (lf 141304358887615) (lf 6789140487533087719438)) (node (lf 1204243) (lf 17114325175) (lf 3285391) (lf 1098986072224333860)) (node (lf 972878684850667668) (lf 186922882973716) (lf 105564793733166) (lf 972878684850667668)) (node (lf 103915460010125) (lf 1990885) (lf 101165472284728) (lf 103915460010125))) (node (node (lf 11476787339) (lf 101717107974297) (lf 3547567) (lf 8781388850795878055956)) (node (lf 6641530511650192507012) (lf 1761479) (lf 3408255) (lf 1153051257985663012)) (node (lf 6509797401) (lf 5973401625) (lf 123158187999296) (lf 6509797401)) (node (lf 12953444497) (lf 16040960235) (lf 1062968266563715099) (lf 12953444497))))) (node (node (node (node (lf 155659) (lf 105564794618000) (lf 130307833233612) (lf 134156257165339)) (node (lf 42333143965709) (lf 105565532897432) (lf 3326221) (lf 9076861015148939018260)) (node (lf 810733705035423876) (lf 14564253833) (lf 7084252365015470014480) (lf 1098987173078155320)) (node (lf 6509764625) (lf 6510288921) (lf 139651667968076) (lf 6509764625))) (node (node (lf 4630683653) (lf 103916265447589) (lf 16443539636) (lf 9076861008551869251592)) (node (lf 7526974222789667537028) (lf 2056347) (lf 3178821) (lf 9076689879462610255894)) (node (lf 7896026202252887867526) (lf 59928551661581) (lf 95667712540696) (lf 140753864851564)) (node (lf 126456052375686) (lf 1826971) (lf 698139315498287116) (lf 126456052375686))) (node (node (lf 4764852231) (lf 101717107957911) (lf 206716105588792) (lf 9076536751577721241612)) (node (lf 44531361898509) (lf 12684992669) (lf 3539285) (lf 7231952429390097743908)) (node (lf 84122774184073) (lf 184724396580940) (lf 1277980) (lf 84122774184073)) (node (lf 11068532865973856059428) (lf 1843297) (lf 1130538756467507222) (lf 11068532865973856059428))) (node (node (lf 1677860873) (lf 4362543159) (lf 17249059040) (lf 8707601871202370748430)) (node (lf 12013723795) (lf 12953559225) (lf 3187075) (lf 1098987171735978020)) (node (lf 1269907) (lf 103367511432038939215151126) (lf 112162266251316) (lf 1269907)) (node (lf 11745452175) (lf 15906676901) (lf 1130512371275055172) (lf 11745452175)))) (node (node (node (lf 1204357) (lf 3691421747) (lf 1957999) (lf 140753326931995)) (node (lf 81000834017453136398098436) (lf 516147) (lf 3522845) (lf 7305649325995941199894)) (node (lf 10256777027746147745798) (lf 13289160840) (lf 95667175669776) (lf 9076861034940148318264)) (node (lf 1315079681447600132) (lf 15101272217) (lf 2080894) (lf 1315079681447600132))) (node (node (lf 13221568645) (lf 134702591025317) (lf 7986667575) (lf 8707538819708075819020)) (node (lf 7527046286980976582788) (lf 532541) (lf 3342661) (lf 9076770944255903072278)) (node (lf 1677910037) (lf 130305886822541) (lf 123155503644696) (lf 1677910037)) (node (lf 466983) (lf 15101305037) (lf 85221547048972) (lf 466983))) (node (node (lf 9597689991) (lf 101717107859607) (lf 3113068) (lf 9076861010750892507148)) (node (lf 5435957261) (lf 8523358271) (lf 3490139) (lf 8781478931584518651940)) (node (lf 119307280507017) (lf 184724396580880) (lf 100067101294636) (lf 119307280507017)) (node (lf 15906218155) (lf 141302345474265) (lf 137999715794980) (lf 15906218155))) (node (node (lf 10268778629) (lf 4362543157) (lf 3162371) (lf 9076861011850404134926)) (node (lf 3557007381) (lf 1153027620231151800) (lf 3416479) (lf 1062939679261327396)) (node (lf 10478020865789331144716) (lf 8191327264458147414166) (lf 105565330604086) (lf 10478020865789331144716)) (node (lf 16040452263) (lf 16577847527) (lf 1130538759554515012) (lf 16040452263)))) (node (node (node (lf 80273610948740) (lf 12282388627) (lf 16577896691) (lf 6051171642093026263048)) (node (lf 112710479093899) (lf 11584834534455200006170) (lf 3457325) (lf 1153011674626949142)) (node (lf 100615582834835) (lf 1925323) (lf 117657408552976) (lf 9076861042636729712710)) (node (lf 125356406513796) (lf 1827037) (lf 1130494775062216712) (lf 125356406513796))) (node (node (lf 13221666949) (lf 9002857885867424759956) (lf 1144050111280365750) (lf 6789140486433576091660)) (node (lf 1215997189231337478) (lf 4094009373) (lf 3260743) (lf 7231871364596804927524)) (node (lf 1677910025) (lf 16040648847) (lf 94568469331996) (lf 1677910025)) (node (lf 466953) (lf 8523620447) (lf 1130538755796418572) (lf 466953))) (node (node (lf 10134610055) (lf 105015642742935) (lf 1720444884026638398) (lf 6124994650483552600078)) (node (lf 9731956873) (lf 12953575599) (lf 3490145) (lf 7305793448880598712356)) (node (lf 119309428007049) (lf 14430134419) (lf 1409068) (lf 119309428007049)) (node (lf 12684992653) (lf 140752589652184) (lf 1062940781927301158) (lf 12684992653))) (node (node (lf 9597722763) (lf 4362543129) (lf 3326211) (lf 7305649324896429572116)) (node (lf 99516339658901) (lf 1630279) (lf 3539325) (lf 140748494864420)) (node (lf 990895282651873420) (lf 1777753) (lf 139650191573046) (lf 990895282651873420)) (node (lf 8781505959233624260750) (lf 16577781927) (lf 16846323792) (lf 8781505959233624260750)))) (node (node (node (lf 1409392645) (lf 11363464596172608782356) (lf 16443654372) (lf 1153003977105915912)) (node (lf 95118293049477) (lf 2056381) (lf 3350935) (lf 9076626829067826954262)) (node (lf 118209782161559) (lf 59928551710789) (lf 100065222246416) (lf 17181868112)) (node (lf 1324087980348203014) (lf 1810587) (lf 1130512367248523272) (lf 1324087980348203014))) (node (node (lf 2617319431) (lf 1499191) (lf 974937) (lf 7969732107153134878732)) (node (lf 11745222795) (lf 12953559213) (lf 3244369) (lf 8707610890496253411364)) (node (lf 48929945346057) (lf 130856783528078) (lf 105563585773596) (lf 48929945346057)) (node (lf 11745452171) (lf 17114603743) (lf 85222083919892) (lf 11745452171))) (node (node (lf 13355901063) (lf 9076653869361651925158) (lf 9445881521099733975230) (lf 7231862345302922264590)) (node (lf 1543675923) (lf 17114325167) (lf 3482023) (lf 9076680879959936892964)) (node (lf 972878684850667656) (lf 186922882859028) (lf 117659421818926) (lf 972878684850667656)) (node (lf 130303739076749) (lf 1990887) (lf 138001057972280) (lf 130303739076749))) (node (node (lf 13624270987) (lf 106115288719513) (lf 3178761) (lf 1098968478964285460)) (node (lf 702645114753925252) (lf 1892551) (lf 3441023) (lf 8707691956389057855526)) (node (lf 4362313745) (lf 6510288983) (lf 1572928) (lf 4362313745)) (node (lf 12953428113) (lf 16040943787) (lf 1062968269717995608) (lf 12953428113))))))
set_option maxRecDepth 524288 in
private def p12766 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19e40aa86e303621aec08a86f50b4e12dc26e848d06ca173418780370bba06940d083d9047e0bd408880dd002e03fc1d980968bbb18840d885dd0d7513be31086e303621aec00d813109de0164331862105f217e625884e708fe172a277c6210262037c37181b10d7606dc36581150dea169c1b284b709ba1234088823f0bf2069a261c4ef09850cbe19784348bbb07b42ee46058e3617e60d083f303da0cf22f0c2ed050d17760f7833c8077116421a401d81861884008801d0075174e21f86f4807f1114365403d807e00f435d8691093b093c28f448988821bd208ac3f702290e8e2098750826b037c09a811086830c541d6433d867a0e8c1a043d389ce122203fc3c100fd0efe1df83d2852f13ec24e82968903123426e84808b97032403445bf882e10d22dac2ed041109061b282410b6916f60978678892b013406c80d70c7a198c03a81e307c30be405a85910969049e25484e9009a049a1b9c315067d0cae33180c50c79096606486628293095412c82a8824f12cc17c411584a2069a089c149024d00ee08a803b0656188402a805100a61b8c34886bb035e1b2c1d083090dda04ec1b182fb021e12dc06f84dd0cf21234089823f0b560a1208ac1150c420cae064866300b206c435d41d783ae0734154424d8e9e1bca121c7470965045636c80530d7604540138679035e1b2c0a882018de6002c009819f8462040a08ac6d900aa1b8c02986bb00a21a44377803b035e1b2c1b9863d0742067c37a82430b4e0d9437986f7096e0bb426e8289091a08c408a80df0cf1067e01d80550dc6014c028869107421aec2e785cd033e0bb437b419f818600ec005801105120a1c11f8211049a0cac16282a9039a02a4100831b03c20bcc24a819e874304b40ab81510dda19e41b180df021d0dce19382f3057f0afc253432f87c2105200ec1db01520c6c19786d9003a0bca1b8c37107420dca2dac5a70b5204422d7c2fd072116ae22286cb04621bca087c2fb021e16a611e84b68b4f0d9417d45998052034c21e40438086043a2c8c4e1091508f626e848c847308f414d82388a970f0417e836c8a3f01843a24461877a0f4a16fc2df08c104a60148073002202a2092c12900260492213c0330321108e18a833a881b109c1ee8422812f005404b872c881710341ed840a89f302243aa84030392137e279849789be125a03fc341067201fc06044e387da0662262c3cf0eb1061629881850afd130616d825c895f0384091449387b20f6c20a4491874a0cea242c719088a1c2a23ac0e1020511ce03b80c0887b01dc054443988720f7c21e44718a62061c2c6445d875e1d6220ec54702f214c21ebc39707ad10661de83d107af0e6c19c43cf875e0bd2083c107079d0f561eb839707a910261d8875887cb0fa417a43cf8a5e05e42a2434d869a0f3c0c5852a879f14bc1a6c187030a15f20bbc16502ed0cae195818502fe1492195c52b02f214fa194c16902ca029a15fc47109620be2151c2110551086e01b80fe83b30ef419d41cf883212ea0c7c4b109ce11fa0a5c4f909f61302057c4f1011f1394262402587c6112c20e83ac80430f9420380af065e10240e1831b02960f1c0e7846908921164194842703aa104c10480c30436009423984bd069a16bc2fc85cd088200840ec85dd092608c423a85bf090a05b404740258436124415185b50b5211042d5818f046200942d342a38922120c10d81d90ba611042e582310b7a05b400f808e83b300840c741cf88ca107c1ef81f90829052e051846d08ce112422c832902960bb4268858d0792181422085e082970a8c0b3846d057e119c16c83e5084e0bb40ea81ff046600dc07f8153029609840e782690b22152c0c0851e839f172c0da8598815f0f942038409015e112422e832b079e07640e782a90837106c20f447b859a0b8223cc4f1088e116e23d84e28833139c25843cf873e0eac199432d88f212ba195c3e503b61022057c32d07ca10242038467079e106423383cf079a1d341f2832b083e112c057432d87ca101c1968467075e1d6a196c3e5080e1024196839f08330eac0ed8332865b0f9420481db08ba11241f284070812106420d874b075e11b415f832c88330f9420f432d839e0aa2194c3e506520cb43ab875b08b610623adc4670eb30ef41e847578eae0f3422d84668eaf0f94194832d0833107c057c419075902ae055800d015d1d5615c840308a5041e0c381810a490406080800f020d1d4e01683eb045e065a3a8c2df08c51c6e12781a68e1b0fd420b82530875086610c82a88e13084412f44d189a21c2421f870c89a31114220871a824f038409344638892118a256c4d109591d3e20b843a83d7038c154408182d202020f2c1eb03ca0aa23a6c3af0e970c54199474987ee069a090c0e102411d060b2874088c311241e2841308c106a61fc81a88e7f059439f449b882e107a23ec47d09351d1e27484a88e8b0fe40d3474389da1352265c4d909951d061d9873f858205da051c3b301451cf615a84508e77126427284f0886f0f6421b47398e5213aa24ac49509ce129a39bc4a105c11cd61bd873386aa0d72398c1bb05860aa2250c4ed09411cbe16280f702e91cb60bb8173058a040a251c47d09451cae070801689db13bc276472989f613e2051c16501460b1c0bb417582ca05d218bc3170671) (ReplayFast.packedGroup 6 0x376004863a803f01440a680490c7e01d409184af01ba19ec00f81708577012431a80c707921adc31a82bb06c912061288323069312ac0f983c90691002603a82510046002425342e985d201ca23fc0c301b20f24143c637050e0d92004c00901ba048a23bc3090dad11be37386eb00760cf222fc68d0dbe1c3436e4127824e0942121c24304a3008c128403b882e00ea032c07500c904e609c850287fb0b040ba407b80f6029a1d1c21701d10e861d9810e857f008c15f8250872b014c118436b86460d96011825106920cbe0f984aa812f18fc1968023012e0942196c07f0c7d09662228258865709a41388562864f014409142e9801e048a171c0970165053e0a6814f045708ac36642bb8c6a0c8c35b42878d8e0c8c31b4285809a096e0e7834e84b310fc369425186460bca126c091002d092e1d8810e848f032c067862a84831d641de803e847f0cf4118c1ef07e60692115c1af0d79067e1f7832e82df0ae427c402187fa0082024c02900910446027811082ab05540cf416382c605ba114c4a5091d05ce26c8172844b136426b4171893e05c2100c4e50931069e27d81a683e7138425f41a989d2120a004c4e70011069e266839482e7133c1ca400988de00220b8c4770011050e02382f8809b013417c40e982ce03a209fc44908bd04860b28170821f05940b940b585761142013c3c50745007603081a88037011c026865a800b001401386e30036011c33180d7004e1b8c00d804d0d76001400e8051016a011c3318073001a07b406040b5804e1b8c00d804d0d760074002814d016a1b2a04bc3d3094d012606c8072804f001418386ed003a111421f86cb0dea1bcc1b5870c803b0014348802700960074371404380a607b40d2403f87360cfa013c01b000a007600e83070dd9007601f8027000a0074376869100960c1c3714027800a007402186ec803b001400e81150ba5007634886bb003a012433c8097004e043c376411181ae01ca024c0490036001418286d9004e0d6437640c981ae030204bc0490036001418286d9004e1bb40a883590cf1010e183801a803b1b2c00e86910d76009e024801b060e001200dc097003604b408886cb004e1bb421f86f50dee00f612985e0804f04443658097003604b437180050b9e1734064867906121b6401380430dee1bcc35d82ed050e0a24125824704560aa409080c301b2035c24a863d0cc61bc40b6807503d20ffc101802103861bbc046803d090e0cb4179412182221b2c00d812d012e1bdc1768289050e091c12581208087025c08886cb000a1bcc37b8051003604b42e785cd049e0a1c14281a1034e0b8c174822507e6010a088c279003502d622280b50dd9025e00d8691012e16f2087c4450b561b2c08786f6812f006c09680970d7606bc08886ca8243173c2e68120812f0014015801b025a014c09f84b500e6138406180d901ae122c04b413f85f21b8a09ac39707360cea090c2090e62082a00dc0050036048437684450d960544298411580a60452090c01b000a054c29841118dee1bcc118810f85da0a22064c00502a600ac070819f0de502d622086f507ee0da412d824c812f198c31e807f80ea02ca032c4b509c2122c059401b8dc6001433c801b00ca10fc37a86f700fe17840a683a10d2101fe11f82530d220d8c09a85a905f5019600d86ed000a055c298403d800a173c2e6831b064e00f431e403b87de00ea021c2a903e60cf200ec4450dd9006e365801b035e1aea00dc00500361a4402886cb003a122201ec0d903ae04a200ec25b0e91006e36586790dc6001406f82410dea06bc35d80530dc60fdc0d3823f05f212dc26e848d0219001631081b70d960014020803d0dc5001631081b70d9606c435d800500c2045437a83650c4206dc36581b10d76001424e8691026e18840d886bb000a01841fc81b70d9617342e7824505ce006c11481550511006e33c8621036e1b2c0d886bb000a1274348806107f206940f686630a3e08fc06f801b019204342408068800b188400286ed028600143718621012e0d8417d84b509c2122c25884e708fe12cc27484a903621aec0db86cb0086017402c801d06e2198c03482510006078405a40438c4206c435d81b70d9604541b8824f0c09001608786790c4206c435d81b70d9605540028691049e017409040058c4204dc3718621012e0d8417d84b709ba123425884e708fe12cc27484a903621aec0328059003a198c0348005008501963718621012e0d8417d84b709ba123425a84e1091606c435d807f000600140328111047e06840f081ed016a198a03fc6210dc6025c1b082fb0962139c23f81b10d7601a4061825903da06941f9807e803b18840d8801d0d75043e310801b03621aec0db86cb09de1a44127805d034207b433181410dc6188404b83610bf20bea00ec00b00b2007419540978c421b8c0d886bb036e1b2c04b824f00ba044c0d0867903da0be400d86630962139c23f810f025a172a087c62103621aec0db86cb049e049204bc6210dc606c435d8691012e016433182010dda04fc1b182fb0962139c064847f021e001403442018d2213bc33c8621036e1b2c04b81550401094612885a787ee068a04bc6910c4206c435d81b70d96045437a809706cb10fc37640978c4204dc04b4245834e069412281e4812f18840db86cb09de)) (q (ReplayFast.packedGroup 6 0x1c0c306860b07f209140e8822703260fac39240198042193c00386270096019c09680190c1a182c0d881b7036a1c0c38786fb00d2004c030805d00b21c5c358866f026201d40a18687096608b40d4819101fa070c0b5808c80d301a412283d9032e065411181cb03ca0aa412481a08097001c313860d0c16012c38b81b1036e06d4381870f0df601841fc824500d30744113819080cb0fe40d2404b800e189c024c71d00820064066804905f100860038627004206d437d4021800e189c025870f004206c4381404b800e06dc31340218c1a182c01081d3032a109c1ec83db044609140f280110346070412482a88093063c0344021844e0082023c11901d100860ee819080130fb40ca4007808e002400380210e05011e0238687060a0c1c04b8712808f01243908047060e1c5a023c0090cde011c02580c301b2193c03281428097012439081530056014c025870280a7014c039404b80921c8418487130e3a0024337804705f212cc3a382510c9e00ac0d7870f035a1bec0e9822d0321012601580490d6201440a38073001219bc01580490d62051c025871701861c741e4825b0285012e02880730186036438e864f07921c74182836b0e25012638e83c902760ddc0248009000e1c0c1ca807106c901261e480090cde032c1bb8009000e1c0c1ca82e88013013c06b804b0e2600bc03983090e42012400486868093035c02587130092193c18287170e3a0c2439080a50d620dc41b180eb019e0f240b6852304961422052c0eb009e035c02587130092193c017871d06121c84039814d0e1e06cc06783c902da1bec1f6819503a20484262850a8097012c387804f01ae02cc0528072816702cc381802d035a1bea059c04b0e1e035c02781ed014a01cc00680c0814b05440ab8687012f0d64390404b809e183430581b30df600b402481af0c9e1c0c02181ed07b20fe40d08195032e1c5c10881d103960aa412b86b100960be4121871c80ff013c039404980ee00a406b804f009201cc37d81d3084e02a4052804d81ee0b141d981748093013c06b81ad0e0607b42394009888a05443874007835a06bc37d870f0ea61c92001c0070006198418380090cc901161088232807b0fdc0d2403b874e0eac19d4007800e000e17b80030043014c11f401b80f20702003c0050196001c142800300a60014010803b0092006c31d403b80a60c1c024801b0c7d0086038851a800f001406580070006014c0248231067a001400183c9060a0d3c25e8747088a10fc22f828704a20454323401b84a20c8c00f4007800a0f24038800300a608c41bb82e88007000c32d80050036199418383090cc2197c01081270076001c026403b81b20c6c190812903b6199a010c157035e197200dc003000a0f2400486610036111432e80210076120c32a403b888a197421f866b007a19b2010c06f029a054432a865306c60bec25a81f306b2197c33483e905ea0c6c1a34009800a0f241bb8305088a10fc32e866b0cd219b41fa803b0e9e09041298655027614bc32f815106b2194a003c4b503e60d1c1e383908007001412c80090042011c00380450d7a0c2406582f90d6e12cc25a81710e8e164431a80b301b2000c179831b064204a40ed86be808b011c02684b50b22011400280cb000a013425a81f307220f1c1a74045800a06bc065832d0d9a036405b81e10b6a1be2003c047025a001c35e868902a6055c17c86730d6a12dc06f823d04d20432003c12d008e013425a84b70b2208f4003815302ae032c03f81af0cea02dc06f804480ff06bc3454007825a1a4c06580b3016e001c022c19d021900860048259000a0a1415d8045004201fc183868f000a032c0b8863b0052036402481390a06004c364812f0cee0554373407f8dca032c02a8049012d008603880050196146a00fc32f0695002612c800500a2053c024824701ba011c00f8009057e18d2004c047000a01440248247009a12cc25a87470b22002405980b70006078c17986430642190432480210c89007e00f86bd06121ada00fc04700a2012402684b50972164400f830900fe18e200fc01f0455037606e82bb8d720c1c35e40dd850a053c028804505760c1c06e42bb808a002431f4285850a0c1c23b42858dca0c1436d4259850a117c15d8259000a0ddc178830b00aa0124123843f0902191c31686450c920f2409d803b06cb09042974259800a0ddc0388259087e032c1e486c30d821b1401d82e98482146212cc005019610fc2228045000a0f241a784bb07a60d64174815104b21b4436a803b016e078c36742e9808a19fc3418681007602dc0f1867c85770ddc142845f05e20c2c02a800506ca0aec022804905e20ba4222843f001211fc323803d0c910d96142845f029a051c22283590ce90a16142836508de1a24241c363027614b21b2c00500e211bc34480cb06c911be002804d096a07cc0658005069e0f240024285850a11bc222843f0d6a1b0c01e86c488df00140288049048e013425a81f307920d3a142c005029a032c1e48285088a1ad222fc377000a117c237868d087e032c1e4813b0dbe1b74370803b048214bc038851888df0c1421f846f0dd1117e0848483060a111421f845f0d8d120e222843f0d921ba4375814d00790d961b1851685d301441744127824e18aa171c2dd055105c603a82e304a1) (ReplayFast.packedGroup 6 0xe7401d808d0669101622085db01ea17b21fdc3fb08090bce22582f287ef112c22483f70869109607a85d8845f169407ac44b045e03d2019c03303a6035606a843c884311341d482a7074a0e742f780250bcd107e225841e87c317ec22085de86a30324297857d02f61512197c321065e0d4218fc2c1024102360e9808c851b06042a3401380260f8211ec479035506ce1c28355076a08f426984d5098613b41ad8451089e0a3418f81a6817f06cc39e4081817e02020f7c2b103dd052e1dc814a824f0b3c093441b8ade04342c0404781e6011a20bc3b7076a162a1fac3b70a39017602e84ae867f0e941d4833e85a30f041b7416982d20b4200ac015001e02a21abc0e501fd0ce6025830e84270e941d48338808f0d5c0234107878e041c281817d0a09021e0438536808f084c023400d801a002c06043e782d208d2064c0c90a5605f429f40c983120322042c089010a1502171c44904220b8a074c21301e603a21efc35d0a2a060c28243bf87be0f6420f4239883608e20cdc09d03350eae20183aa869b0dfc2bd4337878e0d3428181890a290bd611b841705df0efc17a42558026002c08240b7884e02dc090419984aa079207ac3eb084100e601c819907ce0cc204fc09f01ea0482159c3370615037e15980de81430ecc07a80a085d3128423d410f85d20bba050c0a1021d00961fa8024880f0f9c203403f872e00fa053c015014d0ffe17e831087e700a4053436b842e09820fac2dd06d501260fa804882c71ce40b143ed801e004c03943e9855607221f0c00b01fd0046008800b01510d0e162807484670f4c016823280eb03dc03a8284837f0d0c0fb4081837e02021edc3c308c50f4e11983bf032908562258214809301f40244075877e01d411943bf84660fac11b43ab857209640e441c5892e071215fc3a700520afa1a1c51f068503ee16180fb013e04821d3c02900e50e5617e837187820ce219ec2d302c50afe00880a6803b05c400e82bf06790dae2198462861b0bf4186436785fa0cf21a4c49b04690cee239800b08790ca602e81a485eb107c11b42f387d6107a16fc30706750b46150829d046900d611a8237006a0652147c213002d085610a82a884cf0f741ec843a838301f40e0421f892e087a09dc3b7027500661fc801884b70b74147410d85a204320b4c3e902d100e601c84e283df090c0e2410d877204320efc09b0509075623682de83570abc228405b80b60cfa0cdc3b302ed016e239805b067105a601b82f4828f1d1c17940c98306149202cc03300b100ee01c803a8163051c03940ad84ce144a02cc3e703be065201dc1d504b500262fa83ab074e016419d8009060a02b2004c5a10012016401d40ad80b200ec05885b1019203642d0800980b200242e883ab074e06ac2eb8061015903261cf83ab0662016400485d1016216c41d38329001600a42d081ab0bae02b6118833e80b302b405885b101aa00242e880c9009e168402c81ee81930eac1d38169018207c419c40ad816216c406a80090ba205a402d80c103da06b42eb4009816216c40e98033075605941cf8169015a002419840b1816216e406483490bad032606485a103360e521a4c1ed00b208c41b841ef8356175a064c0b10b72013c06481ed0bae07bc0d685d083df059c0b4836681630eac0f785a1074e02c419d836b0bd20c8c06383070bfe0d24128436b80aa0daa0f7c39501620eac1d3833f01620eac1d381ef00ca0cea1cac1b10bad03260b4804f01910cbe19782f286e30eac1d3833900cb0184032436b82ce05a4017801686cf00b400b436582ce059401a80fe803f007c179435d83160d721b1c3df07b210921aec1810a7d08e607b8238843f0aac10f42218e760882142c2c505090d3e0a18754851f10cc147432d823a057a093c455024e09bc223431d899213b405a428781de0dec1aa835d098e11f414342fb813a043a0b7c1b902dd0ba616b8204857f01640d042bb8116072214ac355036706cc278428f823e0982143c2b1031a09c4110408186320202142c0f70241096e1f3819484970ec4125425989be114a12bc42b04a711e405a424f888e049c22a424b88ca0efa124c05d0341091e1d78460848b0ec42304243852a0872107c20f04ca087211fc2c105dd08f61c283ca845702743a04223870a0d7210fc1b90391078e27b84a309e20804155826d031a0b84147821c83c30b84147821e83bb0d541bd83668367023c1ae41938632064a0b1c3b902c5037606e836681fb0edc07e414b86aa0dec215835d029611520d4c3af07a1068e13a82e0832702e4040418f863a0d6a0bac73708a105c61f981a2818b0b1c062416d8452131a0b1c42b08a903161d880c482ab13c4228414f87321d620a1c4f5044a0f2a09dc0fd09fa13b4227413989be071a098c4fd09da1cf2093c45b09fd04561d883fc821b10c422a40fd85a210b422a40df81de058a06ec4cb0a01031604d8176816f00d40c840b387621cfa052c3b102ed025e16a827f05dd015e02b872a811b0fb401c819480eb00cc0ca404b87da00e417a404987fe0702010c21104c100660308244800f006400580070c4e06c40db81b50e061c3c37d803500661a1c32780210e2e010402486b1049e06840f081ed0cde01d406283e08093001c3138131009100860038627036a1bec0db870f0362))) (q (q (ReplayFast.packedGroup 6 0x2da077c73d01de088206dc11706d5005e0c9801701b5071e178874a824709640e3400f8246188c0d886c08017003c005812a824706b40da862480bf017c091421b81c2086a174c07102b108ce119815884a30f1405e841306e502ee0ac836902c1005e05d801680af015c0af416d81be05b412842e184220d0a0d1c2ab034503ce07980f9002d06f60de819283bb0ee4215831d03b90b6e17e83d7046d058e1678162843f100c3aa821f09e50b4611b838907320e6c17783d4852f0e241864261885e0982086c1730b090376086810b01b908561c0821482e706240b9418f84f601120b9c187052e00841e3858907020e441da840b0aae0d3c15784f109ea100c1aa808f0bfa063c0b940d981b215aa151c10b0a250a5e2bf81ff0a3509ae23a836b0205037621880dc842b10ac10a4049821a01220f5c17d0a8505c6217857680930cf42ad40218a62008402440ad8806155a044c2db054500860c4857f03fa161401081c08093061c28d40218ac214c40f58049004202b42ba826b033a07fc205855708061bfc1768704804310cc0b880210ad607fc2ab81b9011103f615c832e809316142b080fd0a6a01240e0c3c708e2146a07ec58f030e146c024c2d3076e07ac0ba82c102ca0f1c23381ff0816155c15781b908060ae4275860f0c221ca414b80fd08ae08342ba840f05aa0124154417582ea14c209cc17d0a7101261e082fd00920d9a044c18d0271012602483170381021e0448086855f1d542ab417582fa151a010c2d902ea09ec01084110651097e140834a847b0b5417040d986fa0362117c04f05a107d6155822e83d715fc0c8c1890a61060615782e882eb10cc0ba4171878607d20b4c04b02d104d61ee8436823b0bf409a402f805e0f9208cc16703d503ee0d58514813f047404f40ad82e2169c0c840958a3606042a3851b012a07e412f409f8232005a04ac51b013e08f418180fb0502011c1428095015908f611e8303878e11c2056c38d015908f60518585081a0d141c2838d0e3102b600b806d0659027e19b825f013e0d643978047050a0e641cb839b012a005c08e85150a1e0b341c281ab09d61ca41c9830306ea10a421980ad04790e4e1fa851d00b6115a1acc25f06b21444287829f859a0a7a1acc51504bf062c2bf40bf872602fa111c02b04bd03b6076822283a30ec4153409f858e027a0e5c1cb03a20aa20a9c1530b150d2e07b815c8433112c10c433f859e162a19ac465048d016e207805a866703b43424331868a0d3a139c387042b09cc13041af842a06ba0a9c42d0ae501760a9805d02e90cbe228873901f90c96219813f878a04fa17dc0f7008e0a140bb811d00d6056a09fc46d027d0ba6174875485f3045c08d817685e70e2423483d485df0e5422c854a85c711941ea42e1857a0a8a053c031014e03fa098c13101f90b4606983a684eb0b140cd413985721d5420181388287050c39e405984ea01620f0c4f109ee080425181e0854f0e3c3ac429f84de0162130c4790e790946077873480a300ac028417585aa05d2034c02500d1085e10b8117098109361c783d4846f0e243ac4231876e115a117c4f309ee125c25183e905220b82116c4030e4d084e0c686fc83e70f0417e8422834f063c0d341f185fa0b420e7c26f047901b6037806d002d070e1a381cf05f106be21d82e3086903560ed80d482c7058c0d541a586aa02fa0d0c03d04c206820cbc3d90869064616c83da82ef026412641278856049a0a9c2d502a505d613d870882a709ec01040f58e7a0dfc0a140d986aa03b405f40d78e8606aa058c42f0e0100ee15e803a80e70ecc17d4059855e05d202ac2b50e6e1cf2021c07102c100ee108827b046d00ce108827b05aa0972016c3bd07590096012803b00950096016802500ca01840584025804a06c40db84250ba900b60128063061d009606b8073004a179c2cf822d0be60c8401685ad04a212ac0f980cf069500b60168059073a0642012c02500b20bcc19a8608804b009402180330bd6112c22683f1080e0f8a019c05500660194058c23103da0cfa019c0d7064202c4183860101b2180406b8059074a0e741e883c90a42032c06785bb006616ca06cc0c301b216cc01183c9065d02c6226844b07e20f8c1f585d9035e112c22683f107c60fac18380b106b2180a058c0b1066605dc2e140b18bc605dc2e04043804a113422585a307e20f8c1f585a4804b035c012859d0086164c12884ab03e60c942ca80b10b2e07b403240b1835e08bc2cd4043881e0164019833e804b00941f585ed004a0fac18383d9081e180c1ac85c302ee17940d785d900860cfa012c02d032a074c03980f5005a06540e183a5073a11341d482a7004a035c19083fb09b612b412885b7087e0c1c0d2405180a202c207ac4050841035e2fb80730be211341d482a7074a0e741f5802501ea0f82039c21305ee1134225829f08920a94185830f005a107c0f88331009e035c20a807307b2054c1778196845b016419a419183a608b406c81910e5e02aa109c2f70425107e17b83a90921101e1f585ec864b0c94063834a866b11342034331805a04440ab830a845b074c06c812882ef0a7c1ce822d02a20cc408080d902ed0cce22285e4866300b4116815104bf0fb408141a5883e180a046c1a504bd01661d4839d06660164198403b8752) (ReplayFast.packedGroup 6 0x72c3948048809b0044013809503661622022c02700aa009c00880950b120ed401c80a3009a15e41bc8057068a0112026c027002202542c480a300ae01341da857901320d141bc82d300760f2c2b284d3050a1cbc39483970736016c1184057804e145202ac35d0a0d011601d83cb008a134c394841a809b00e42c0404583760b1c0b281f90aca03dc13e8045004a022201cc039013e0f1c04580270246011a01cc04d004e00e402a81890a51015601c809f0ac9013601c809f0aca062c288403b876a03d201cc03904e610a400a812d013e0f1c19b8097053204fa01cc055007200ec05180568077027c0644039813e009c02a80950b1202d415a80390316090c0e7804d0852027c1e3803b0a2500e60518027012a16241da834d08a213d411283cb007215e205ac09f004e0f7a02ac0b5008e094404f801100a902d6008809f066d02be0fc8010813f02d40578015013e022a05ac17d015d022e04580af025a02440c38510811702bc10380150766059439e84f1011e022c1a980ec815f14c405780b10146009c04a8589016a02de013851a816b161404d81b28163009c10340af802214c2050c22b008d026e1a285848133143c0c5855c812f066c1a84093808e06240be806b045609d42b2406b804e024429d40558a4e0a7c295404780ae009e00881ff0afe060c00881ff004e004404d82c7024203ac0ef8055078e15ac2c2838508da1034046804706461942013c0270a7d015600880a30a7e00440518027804e14e41668058804f07ec00840218772037200bc09303790056096810c8023155c00b8055004200441e3840d0572114427882010ad6146c1c280150b120e34391802708cd00561da8015028603ac1a283fd0766161202ac021040d011e05f814280430e1400b8021008e026439e84f10402009e15c818d04e2009c10e8575041a09fc12d4047802e00441e3804704560b042058467012e02dc1e384670ad601542018212808f008400b8011078e119c023827f023e0b5404b829b03fa09740d0806b04aa0562023c011008e028415b818d065603ba050c56d01fa158a010c02101420ed42c440a18022103418d840b055e162427584f108060d3c04783550c0e069a04cc0110ad501562c381310ae1008600b802104561612010c0110ad6151c1438588802f00842a8801700220f1c0508021002e15e201cc3450a29009e158818d041d00860138021004e00e42aa8071071a0ffa01cc027002215341e3837f009a073c2a78429085600ec2ac40278072009c3aa84f10402100c137818d022d009e01c802700221d5427b84a3078e068c16482cf059615b419285628073004400b856703c606aa013c011002e00e402a8385013215a413781cf030210a4013855e81431034205846d045902661da81ab069e0d5427584f109ee023c25181a70526068a02ac5670b060e141e3804d039e15c4214803b85ba04fa01cc417002e00441e3846b081a0e1406b83cb007206ac27584f109ee023c2518613034e0d5419f81a28073159c2c181270b0d005e00b80390042154201cc055002200ec00b85650766028418a80390e7a13c42798201092e14540c68005019e09c40f740558316005c008803b0a220aac0c6826d0132020c155873d00aa13cc14881c481330e8407581e10e79005e00b803a811b1cf4057835e802f066c14e807301e2028404e819300da005a03ac071062501361bf826504c100561bc81a48023004400a8337002a013402bc10d0a61013600a80110339005603a8285002a013400885570b0a020c05c857f043e158200ac01100ea005402b804d01f2155c2c4808d0af2058c2c3408d880615d409d858e810f10ac0b84075802200ee2a381830afd00860c5850c802b082c008c091002200ec07b831f013207f402b802106c2158414082bd010e092400a857504ce02c201dc281002207f40108385057a0f1c2a3807505b202342ba803b01d60a5405a408d84d210bc129407586c2119c2c78097085610e42ba82690e21004610380f7063e1cbc1cd8397009a0a0403a802106760d840b7801104be0b7c0ac40758e5e0e6c1cb80f7063e013414082bd078e0b5c05e807505c20a842ab80bb070a023205dc3b5082606fc2c481ed0ea207dc2cc80ba811b146c1988584807708440fe8281057a08cc01d82f502360efc046416f85020b8205ec281057a07f4233810e810f0a04174403f817a00fa02bc27d00ad00fe209803e810b021c0428552806b126c01a40b9878e075200ac3d3032a08e2008c285009a0054008812a812314c4048817d021a070404fc22b0a8d02460c483c7066e048c0b98578811711241e28340808707ac29640218b1202e42b080210085011e04885488043027c0ff809f0636008414080470aae06e42a3808b0755027e04a855702de146a048c53701fa14f2023c04701ee0a14048809902ee027c0358158808702e40f982590086161212cc0950409081e146851a83e702e401081c1045605d205cc0b90b1215fc0c18547058a066c01080f9871a0bea05cc589012a081a02bc211058a03dc14282f90465010e0388281008607cc1c680f90172015a0e5c72f073a03dc0b28281057a0b5410881cb0089090e1bf858880870e340214221834200ca0cec3c7024709d41a840b184d2067405841178562090c09140b78582)) (q (ReplayFast.packedGroup 6 0x11402581b50d2d007630f80310b9206d40db81b10d2e1a8434e806100d1003628e81790a9100260438152800f01d400e804100160164013805f000a024c17282eb005a019c1ce8009001a07e420580ab010201b40248439019e011c026864b0886001a006c01d0b12024c013837b0a8e15842c781dd00d60ee421582d30072093a004c067073e00b400282eb05ca024c00e80410016009c02c8009005200ec1f9805b00f201fc1f88054801300b400282eb0126010402c800d00fe0024268400d80ce0e7c1ce800505d60b940208059001a02040f3802f0551003603380930016003402780990616124c03d404f8082013c033801d00160164049800505ca0bac1cf80c100fa0bfc02ac4d1035e0152017c06d0232039c017400980c6102c1f7801d00de0b5c0f48439086a0864023800880df00740cf4063803a07e40cf405f8016146a02ac4d100aa1212026c0470c99010600e8027005a019c04d839d073e0c4c18882ed060205840af80e1006e04140958169047900fe1768004803b013400e83fe806b1a7c0a286ae80331aac008861d06120c1c35186a7003200d431840198d56004430e8075045d004600881b50d29004603a80630b8a171c0db81b10d3e1a6c01f80190d4e0ce4020831b002100fe1738227051100be03a815c803b01bc00e82f7009a017c04a809306de047c02f803f012a0c2c03d813506d9007600e805f009a0c1402c8073011a00bc3834073888a017c0268305011a00bc38a401d809a007200ac0730029016e02d80148137093400a40998832005204bc1d90029008e0118014812b053c00a409385c60052048c2970029023e1258014811b06a400a408b846e0052041c115002901fe120801480f70f3c00a40678eb2005202fc3bb002901361c580148087119400a403f87a2005201cc263021203ac099815d0a6100b622e8014803b00e400a4003802a0ec411b80030037091400a4003802a009c01680b303a6013402f81cd03f2028c298811501d600c41d8824b00ce030c160816505ca0bb41e68003007e006a001c0c30b12022400e808d00fe000c0d68082807f017401f8033035e014c021405f81460454059803101c20c9c092847500be00fc187406580ae0d22016c01507621d640b282c10186019c00a80b3022a092c1d8802700f60194016827b05da10341118628805b0b5408783cd00360174108802c80cb01ec01381250186162400a8531022a03ac05980310496019c0268065079a0bb4044808b011b09e430d408b825201fc18384228113042c035857680cb0054061820505ae0ec4032823e81071a64065865680f700541d8823680cf019c038c0270a6101961768460803700c4081826b08ea0394071825d07ee05241d681e503ae100400d403f842209ec15e83e700c900e603882b305b5002e01c858900ee00543ac807b001600fc234407b800a01de1c48014807300e4005857e80eb0e3c00a403f807e01d2039c38900e1016e1de842300f6076201ac323000100b602b80348017002c016858500e606e4201875509e6125c02d80150572072404180b30a8d002e0058556805b00541d782a7002a00b41d782370b1100b6298801506c208ac19a8547005a09e4298407383fa1582002c3d50029000e002800301a2032c30b405b856e0aea02cc157002a016417683d480b3009c2a38077004e0054039803b00b2020c0ab805b0b1201c608e875880b705fc131816d00b61594217827d0add0166038808904fa145428982cb00b1022603880730106144404480de80e701c40ab814d002a053c0a8807300da0f5404085b4811308a427b80fa80ef00540ab845c80e703a41d1828280d70dec039401784f601aa007c017001d01d6101800b041101ce0a587330516023c0aa404387f20c3a000c043002212f4000814680d7084416a822080cb0af40c7405b86f6094a02bc3dd032d01561b185be805b16242c7838304ad008e1d783150059007e0118323019a007a00bc141026e19c2007c619025e187a005c00b03fe15fa005c015018a015402b80150eb200541d7800f00b60b0c02b8071002e0c4c188804b060203cc0b0815b04fa002c14783e50475003e02b801500e207ec22e840d06260c440258065001d016e00a81ff05a20bca02bc1ff0afe00541c580c500b6162201cc039002a015c02dc547055a0dec1aa845109e2023c1ad82f1071e01d202bc03900ab14c40bd85468073005402680c302d600e41c78530809b102400a4039802a146c2a38277018a01340cd80a50106155c02380390b09013616280d88093059c10b819901b5011e0568584808b091c00a40118022070a021c011068d00ee03b80d307e500e60fa8754804f074400ac58d002300440c88014802300540c580270022025428b803902c6147200ac03b002a05ac0ba403b802a05ac058401580760114023801503fa041a00ac10700d614940488139007215241698015078e1cf410a838709d6010c3948231081e0c541b88101081a16bc1994047808a00ec06440458076011405081c0808b00ec0488337008a024c299404580760cdc023807301d60ecc04e8045079200ec19b8047038e0232022c03b012200e41e3846b081a1c7a01dc0b1008a02bc00880a3008a02dc04d80110146009c04a8589076a00e4026858706f200ec1e5856709a6) (q (ReplayFast.packedGroup 4 0x402180030012001c02b821104f6003c15e812d0026126c257823500660d940cc803c802f0af4152839d004a022c004827b00ca001a001c01d025a000c080401580ee0ffa000c12d00020404007c0030039000600d800f002a162400e827b025a004c0898000802b0114096801d001e004c257801503f2005c0008588802b003c0968023002612bc0058029008e102c3178615027a192a007c00b025a003c10d8090801f002c00780370121003e0968357001d002e00e800b001b020c00c400b825a007c00e8027004200ac07f81110016023c0198015001300240064019825a006200ec12d0039000e001805e8017002c0294029810a017a013c00b0445008e00580a68043002c028401f80160fb200ec18500bd006620e805e802305fc02f4007800e0172007c07703e10006005800102160a8c0bc853c801b0034002812f01121622006c00b0872001c09285c70b8a001402f8003001e008c1a9802d06ee16240bc800d004214f2007c439000e0494002800f007e00d2007c00b0872001c092805f0d56000c00880190c3a196415f80c70c610016003853080031ab40228005004e1a9400783070d52000419083230d6618cc014800b03b603540548319012d003e01386a500ea14c4017861f003e18cc00e800e805f0c3c013c3090c3e) (ReplayFast.packedGroup 1 0x1857f000201c4008854680070014000c01d001a002c00a801d0002010c0018017003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12766 : (runProg 5 (evenMask 217) (s12766,get4 s12766 0) p12766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h79 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u17 := (R (R (R (R Z4237 u15 15) u56 56) u79 79) u120 120)
  have u81 := (R (R (R (R Z4238 u15 15) u56 56) u79 79) u120 120)
  have u33 := (R (R (R (R Z4239 u15 15) u56 56) u79 79) u120 120)
  have u97 := (R (R (R (R Z4240 u15 15) u56 56) u79 79) u120 120)
  have u100 := (R (R (R (R (R Z5273 u15 15) u36 36) u56 56) u79 79) u120 120)
  have u42 := (R (R (R (R (R Z5294 u15 15) u56 56) u79 79) u106 106) u120 120)
  have u62 := (R (R (R (R (R Z5308 u15 15) u56 56) u79 79) u120 120) u126 126)
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s12766 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u88 (R Z1248 u84 84) 88),(R u113 Z2726 113),Z6640⟩,⟨Z244,Z1451,Z3355,Z7213⟩,⟨(R Z508 u106 106),(R u103 (R u100 Z1798 100) 103),Z3885,Z7586⟩,⟨(R u16 Z792 16),Z2249,(R (R Z5267 u15 15) u79 79),(R u16 Z792 16)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1333 u58 58),(R (R Z2994 u124 124) u126 126),(R Z6798 u104 104)⟩,⟨Z291,(R u93 Z1493 93),Z3615,(R Z7352 u64 64)⟩,⟨(R Z559 u79 79),Z1936,Z4871,Z7825⟩,⟨(R (R Z983 u81 81) u84 84),(R u109 Z2318 109),Z6010,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z92 1),Z1370,(R u60 (R u52 Z3061 52) 60),Z6954⟩,⟨(R Z347 u79 79),(R u93 Z1529 93),Z3707,(R Z7498 u58 58)⟩,⟨(R u16 Z576 16),(R (R u103 Z2028 103) u104 104),(R (R Z5064 u15 15) u79 79),(R u16 Z576 16)⟩,⟨(R Z1091 u81 81),(R u109 (R u103 Z2419 103) 109),Z6208,(R Z1091 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1409,Z3261,Z7086⟩,⟨(R u65 Z434 65),(R (R Z1628 u24 24) u64 64),Z3854,(R Z7530 u64 64)⟩,⟨(R Z617 u80 80),Z2189,(R (R (R (R Z5231 u15 15) u56 56) u79 79) u120 120),(R Z617 u80 80)⟩,⟨Z1148,(R u113 Z2515 113),Z6506,Z1148⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R Z2782 u120 120) u126 126),(R Z6680 u58 58)⟩,⟨Z263,(R (R Z1465 u84 84) u124 124),Z3382,Z7307⟩,⟨Z512,(R u100 Z1859 100),Z4762,(R Z7705 u104 104)⟩,⟨(R u16 Z796 16),(R u100 Z2273 100),(R (R (R (R Z5299 u15 15) u56 56) u79 79) u120 120),(R u16 Z796 16)⟩⟩,⟨⟨(R u65 Z62 65),Z1345,Z2999,(R (R Z6882 u58 58) u64 64)⟩,⟨Z296,(R u93 Z1499 93),Z3633,(R Z7369 u64 64)⟩,⟨(R Z563 u79 79),Z1956,(R (R Z4924 u15 15) u79 79),(R Z563 u79 79)⟩,⟨(R Z988 u81 81),(R u109 Z2325 109),Z6046,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),Z1391,(R u109 (R u93 Z3147 93) 109),(R Z6958 u64 64)⟩,⟨(R u16 Z358 16),Z1553,Z3718,Z7513⟩,⟨Z594,(R (R Z2052 u36 36) u39 39),(R (R Z5072 u15 15) u79 79),Z594⟩,⟨(R Z1119 u24 24),(R u16 Z2453 16),(R Z6290 u64 64),(R Z1119 u24 24)⟩⟩,⟨⟨(R Z163 u36 36),(R u60 (R u20 Z1422 20) 60),(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7092 u58 58)⟩,⟨Z455,Z1645,Z3868,Z7537⟩,⟨(R u109 (R u93 Z664 93) 109),Z2225,(R (R Z5241 u15 15) u79 79),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 Z1178 88),(R u113 Z2556 113),Z6550,(R u88 Z1178 88)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u93 Z1281 93),(R u103 Z2830 103),(R Z6688 u64 64)⟩,⟨Z275,(R u29 Z1474 29),Z3489,(R Z7312 u104 104)⟩,⟨Z536,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z4771 u15 15) u79 79),(R Z7732 u64 64)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z2291 u106 106) u124 124),(R (R Z5698 u56 56) u120 120),(R (R Z930 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z66 65),Z1349,Z3018,Z6930⟩,⟨Z300,(R u29 Z1505 29),Z3642,Z7390⟩,⟨Z567,(R Z1971 u104 104),(R (R (R (R Z4933 u15 15) u56 56) u79 79) u120 120),Z567⟩,⟨(R u52 (R u20 Z999 20) 52),(R u109 Z2359 109),Z6082,(R u52 (R u20 Z999 20) 52)⟩⟩,⟨⟨(R u65 Z116 65),Z1395,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z7035 u58 58) u64 64)⟩,⟨(R u16 Z371 16),(R u29 Z1566 29),Z3756,(R Z7519 u58 58)⟩,⟨Z605,(R (R Z2056 u36 36) u56 56),(R (R Z5211 u15 15) u79 79),Z605⟩,⟨(R u88 Z1132 88),(R (R Z2483 u80 80) u104 104),Z6382,(R u88 Z1132 88)⟩⟩,⟨⟨(R u100 Z185 100),(R u60 (R u20 Z1428 20) 60),Z3318,(R Z7187 u64 64)⟩,⟨Z486,Z1712,Z3876,(R Z7542 u104 104)⟩,⟨(R Z718 u80 80),Z2239,(R (R Z5249 u15 15) u79 79),(R Z718 u80 80)⟩,⟨(R u88 Z1184 88),(R u113 Z2613 113),(R Z6572 u104 104),(R u88 Z1184 88)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u93 Z1293 93),(R u113 Z2927 113),(R Z6763 u64 64)⟩,⟨Z284,(R u93 Z1484 93),Z3566,(R Z7324 u104 104)⟩,⟨Z542,(R u109 (R u103 Z1912 103) 109),(R (R Z4779 u15 15) u79 79),(R (R Z7800 u58 58) u104 104)⟩,⟨(R Z934 u81 81),(R u109 Z2314 109),Z5986,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),Z1357,(R Z3048 u124 124),Z6949⟩,⟨(R u103 Z330 103),(R u62 (R u29 Z1509 29) 62),Z3651,Z7492⟩,⟨(R u16 Z571 16),(R (R u103 Z2024 103) u104 104),(R (R Z5059 u15 15) u79 79),(R u16 Z571 16)⟩,⟨(R u29 Z1044 29),(R u45 Z2394 45),Z6150,(R u29 Z1044 29)⟩⟩,⟨⟨(R u65 Z126 65),Z1404,Z3242,Z7066⟩,⟨(R u88 Z391 88),(R u93 Z1583 93),Z3763,(R Z7523 u104 104)⟩,⟨(R Z612 u80 80),(R u42 Z2151 42),(R (R Z5221 u15 15) u79 79),(R Z612 u80 80)⟩,⟨(R u88 Z1136 88),(R u113 Z2506 113),(R Z6440 u58 58),(R u88 Z1136 88)⟩⟩,⟨⟨(R u65 Z226 65),(R u60 (R u20 Z1433 20) 60),Z3328,(R Z7207 u104 104)⟩,⟨Z499,(R (R (R (R Z1788 u33 33) u36 36) u39 39) u51 51),Z3880,(R Z7551 u64 64)⟩,⟨(R u16 Z788 16),(R u42 Z2243 42),(R (R Z5259 u15 15) u79 79),(R u16 Z788 16)⟩,⟨(R u88 Z1229 88),(R u113 Z2617 113),(R Z6622 u104 104),(R u88 Z1229 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R u62 Z2754 62),(R Z6644 u58 58)⟩,⟨Z247,(R (R Z1461 u84 84) u124 124),Z3373,(R Z7214 u64 64)⟩,⟨(R Z509 u106 106),(R u103 Z1809 103),(R (R Z4734 u15 15) u79 79),Z7625⟩,⟨(R u16 Z793 16),(R u60 Z2252 60),(R (R Z5279 u15 15) u79 79),(R u16 Z793 16)⟩⟩,⟨⟨(R u1 Z42 1),Z1335,(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6803 u58 58)⟩,⟨Z293,(R u93 Z1494 93),Z3619,Z7360⟩,⟨(R Z560 u79 79),Z1937,Z4889,(R (R Z7831 u58 58) u64 64)⟩,⟨(R (R Z984 u81 81) u84 84),(R u109 Z2319 109),Z6016,(R (R Z984 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z99 1),Z1380,(R u60 Z3062 60),Z6955⟩,⟨Z353,(R u93 Z1531 93),Z3708,Z7499⟩,⟨(R u16 Z583 16),(R u103 Z2029 103),(R (R Z5067 u15 15) u79 79),(R u16 Z583 16)⟩,⟨Z1095,(R u109 Z2420 109),(R Z6224 u58 58),Z1095⟩⟩,⟨⟨Z141,Z1413,Z3263,(R Z7087 u104 104)⟩,⟨(R u65 Z440 65),Z1639,Z3860,(R Z7531 u104 104)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2198,(R (R Z5235 u15 15) u79 79),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1167,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6508,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R Z2784 u120 120) u126 126),Z6682⟩,⟨Z267,(R u29 Z1468 29),Z3385,Z7309⟩,⟨Z522,(R (R (R u100 Z1865 100) u104 104) u116 116),Z4763,(R (R Z7709 u58 58) u104 104)⟩,⟨(R u16 Z797 16),Z2275,(R (R Z5302 u15 15) u79 79),(R u16 Z797 16)⟩⟩,⟨⟨(R u65 Z63 65),Z1346,(R u60 Z3005 60),Z6887⟩,⟨Z297,(R u29 Z1502 29),Z3635,(R Z7375 u104 104)⟩,⟨(R Z564 u79 79),Z1960,(R (R Z4926 u15 15) u79 79),(R Z564 u79 79)⟩,⟨(R u20 Z992 20),(R u109 Z2326 109),Z6058,(R u20 Z992 20)⟩⟩,⟨⟨(R u1 Z103 1),Z1392,(R u109 (R u93 Z3150 93) 109),Z6987⟩,⟨(R u16 Z362 16),(R u29 Z1554 29),Z3722,(R Z7514 u104 104)⟩,⟨Z595,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R Z5134 u56 56) u120 120),Z595⟩,⟨(R u88 Z1122 88),(R (R Z2456 u46 46) u64 64),Z6358,(R u88 Z1122 88)⟩⟩,⟨⟨Z172,(R u60 Z1423 60),(R (R Z3313 u124 124) u126 126),Z7093⟩,⟨Z459,(R u88 Z1647 88),Z3873,(R Z7538 u64 64)⟩,⟨Z671,Z2235,(R (R (R (R Z5243 u15 15) u56 56) u79 79) u120 120),Z671⟩,⟨(R u88 Z1179 88),(R u113 Z2557 113),Z6556,(R u88 Z1179 88)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1286 93),(R u103 Z2833 103),(R (R Z6705 u58 58) u64 64)⟩,⟨Z276,(R u29 Z1475 29),Z3491,Z7313⟩,⟨(R Z537 u15 15),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z4772 u15 15) u79 79),Z7761⟩,⟨(R (R Z931 u81 81) u84 84),(R u45 Z2302 45),Z5956,(R (R Z931 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z67 65),Z1354,Z3044,(R Z6931 u64 64)⟩,⟨(R (R Z322 u15 15) u39 39),(R u29 Z1506 29),Z3644,(R Z7391 u64 64)⟩,⟨Z568,(R Z1972 u104 104),Z4980,Z568⟩,⟨(R u52 (R u20 Z1004 20) 52),(R u109 Z2364 109),Z6088,(R u52 (R u20 Z1004 20) 52)⟩⟩,⟨⟨(R u65 Z117 65),Z1396,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7039⟩,⟨Z380,(R u29 Z1568 29),Z3758,Z7520⟩,⟨Z606,Z2083,(R (R Z5213 u15 15) u79 79),Z606⟩,⟨(R u88 Z1133 88),(R (R Z2485 u80 80) u104 104),Z6394,(R u88 Z1133 88)⟩⟩,⟨⟨(R Z188 u84 84),(R u60 Z1429 60),Z3320,Z7202⟩,⟨Z488,(R (R (R Z1735 u33 33) u36 36) u50 50),Z3877,(R (R Z7543 u58 58) u104 104)⟩,⟨(R Z719 u80 80),Z2240,(R (R Z5252 u15 15) u79 79),(R Z719 u80 80)⟩,⟨Z1186,(R u113 Z2614 113),Z6584,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1307,(R u113 Z2928 113),Z6768⟩,⟨Z287,(R u93 Z1485 93),Z3570,Z7330⟩,⟨Z546,Z1924,(R (R (R (R Z4780 u15 15) u56 56) u79 79) u120 120),(R Z7801 u104 104)⟩,⟨Z936,(R u109 Z2315 109),Z5988,Z936⟩⟩,⟨⟨Z88,Z1358,(R Z3049 u124 124),Z6950⟩,⟨(R u103 Z333 103),(R u62 (R u29 Z1510 29) 62),Z3689,(R Z7493 u104 104)⟩,⟨(R u16 Z572 16),(R (R u103 Z2025 103) u104 104),(R (R Z5060 u15 15) u79 79),(R u16 Z572 16)⟩,⟨(R u93 Z1070 93),(R u109 Z2409 109),Z6156,(R u93 Z1070 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1406,Z3245,Z7082⟩,⟨(R (R Z401 u80 80) u104 104),(R u93 Z1590 93),Z3816,Z7524⟩,⟨(R Z613 u80 80),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z5223 u15 15) u79 79),(R Z613 u80 80)⟩,⟨(R u88 Z1137 88),(R u113 Z2507 113),Z6496,(R u88 Z1137 88)⟩⟩,⟨⟨(R u65 Z227 65),Z1440,Z3333,Z7208⟩,⟨Z502,(R (R (R Z1789 u33 33) u36 36) u51 51),Z3881,Z7559⟩,⟨(R u16 Z789 16),(R u60 (R u42 Z2245 42) 60),(R (R Z5262 u15 15) u79 79),(R u16 Z789 16)⟩,⟨(R u88 Z1230 88),(R u49 Z2682 49),(R Z6624 u104 104),(R u88 Z1230 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z2757 u50 50) u56 56),Z6646⟩,⟨Z261,(R (R Z1463 u84 84) u124 124),Z3375,(R Z7275 u58 58)⟩,⟨(R Z510 u106 106),(R u100 Z1848 100),(R (R Z4751 u15 15) u79 79),(R Z7626 u64 64)⟩,⟨(R u16 Z794 16),(R u60 (R u42 Z2254 42) 60),(R (R (R (R Z5281 u15 15) u56 56) u79 79) u120 120),(R u16 Z794 16)⟩⟩,⟨⟨(R u1 Z43 1),Z1337,(R (R Z2996 u106 106) u124 124),(R Z6815 u58 58)⟩,⟨Z294,(R u93 Z1495 93),Z3620,(R Z7361 u64 64)⟩,⟨(R Z561 u79 79),Z1940,(R (R Z4904 u15 15) u79 79),(R Z7846 u58 58)⟩,⟨(R (R Z985 u81 81) u84 84),(R u109 Z2320 109),(R Z6020 u58 58),(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z100 1),Z1388,(R u60 (R u52 Z3072 52) 60),(R Z6956 u58 58)⟩,⟨Z354,(R u93 Z1532 93),Z3710,(R Z7500 u64 64)⟩,⟨(R u16 Z584 16),Z2045,(R (R Z5068 u15 15) u79 79),(R u16 Z584 16)⟩,⟨(R Z1116 u24 24),(R u109 (R u103 Z2422 103) 109),Z6286,(R Z1116 u24 24)⟩⟩,⟨⟨(R u20 Z153 20),(R u60 Z1417 60),Z3300,Z7088⟩,⟨(R u65 Z441 65),(R u88 Z1641 88),Z3861,Z7532⟩,⟨(R u109 (R u93 Z654 93) 109),Z2209,(R (R Z5236 u15 15) u79 79),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u88 Z1175 88),(R u113 Z2553 113),(R Z6524 u58 58),(R u88 Z1175 88)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1254,(R (R Z2786 u120 120) u126 126),Z6684⟩,⟨Z268,(R u29 Z1471 29),Z3427,Z7310⟩,⟨(R Z533 u15 15),(R (R u100 Z1866 100) u104 104),(R (R Z4769 u15 15) u79 79),(R Z7710 u104 104)⟩,⟨(R u20 Z894 20),(R u100 Z2277 100),(R (R (R (R Z5303 u15 15) u56 56) u79 79) u120 120),(R u20 Z894 20)⟩⟩,⟨⟨(R u65 Z64 65),Z1347,(R u60 Z3006 60),Z6918⟩,⟨Z298,(R u29 Z1503 29),Z3639,(R (R Z7376 u64 64) u104 104)⟩,⟨Z565,Z1967,(R (R Z4931 u15 15) u79 79),Z565⟩,⟨(R u52 (R u20 Z993 20) 52),(R u109 Z2328 109),Z6068,(R u52 (R u20 Z993 20) 52)⟩⟩,⟨⟨(R u1 Z104 1),Z1393,(R u109 (R u93 Z3151 93) 109),Z7017⟩,⟨Z366,(R u29 Z1555 29),Z3733,Z7515⟩,⟨Z599,(R (R Z2054 u39 39) u56 56),(R (R Z5209 u15 15) u79 79),Z599⟩,⟨(R u88 Z1124 88),Z2467,(R Z6370 u104 104),(R u88 Z1124 88)⟩⟩,⟨⟨(R u100 Z176 100),(R u20 Z1424 20),(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7094 u64 64)⟩,⟨(R u42 Z475 42),(R u88 Z1650 88),Z3874,(R Z7539 u104 104)⟩,⟨(R u16 Z682 16),Z2236,(R (R Z5246 u15 15) u79 79),(R u16 Z682 16)⟩,⟨(R u88 Z1180 88),(R u113 Z2558 113),(R Z6560 u58 58),(R u88 Z1180 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1287 93),(R Z2835 u120 120),Z6726⟩,⟨Z281,(R u29 Z1477 29),Z3498,Z7318⟩,⟨(R Z538 u15 15),(R u109 (R u103 Z1899 103) 109),(R (R Z4773 u15 15) u79 79),(R Z7779 u58 58)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R u45 Z2312 45) u46 46) u61 61),Z5960,(R (R Z932 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1355,(R Z3046 u124 124),Z6946⟩,⟨(R Z323 u39 39),(R u62 (R u29 Z1507 29) 62),Z3645,Z7490⟩,⟨Z569,(R Z1974 u104 104),(R (R Z5053 u56 56) u120 120),Z569⟩,⟨(R u52 (R u20 Z1005 20) 52),(R u45 Z2383 45),Z6094,(R u52 (R u20 Z1005 20) 52)⟩⟩,⟨⟨(R u65 Z118 65),Z1401,(R (R Z3234 u61 61) u64 64),Z7054⟩,⟨(R u88 Z382 88),(R u93 Z1580 93),Z3759,(R Z7521 u64 64)⟩,⟨Z607,(R u45 (R u42 Z2084 42) 45),(R (R Z5216 u15 15) u79 79),Z607⟩,⟨(R u88 Z1134 88),(R (R Z2486 u80 80) u104 104),Z6408,(R u88 Z1134 88)⟩⟩,⟨⟨(R u1 Z195 1),(R u60 (R u20 Z1431 20) 60),Z3322,Z7204⟩,⟨Z496,(R (R Z1763 u97 97) u106 106),Z3878,(R Z7544 u104 104)⟩,⟨(R Z720 u80 80),Z2241,(R (R (R (R Z5254 u15 15) u56 56) u79 79) u120 120),(R Z720 u80 80)⟩,⟨Z1190,(R u113 Z2615 113),(R Z6610 u104 104),Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1329 u58 58),(R u113 Z2933 113),Z6777⟩,⟨Z288,(R u93 Z1486 93),Z3589,(R Z7331 u64 64)⟩,⟨Z547,Z1925,(R (R Z4783 u15 15) u79 79),(R Z7810 u104 104)⟩,⟨(R u20 Z941 20),(R u109 Z2316 109),Z5992,(R u20 Z941 20)⟩⟩,⟨⟨(R u1 Z90 1),Z1359,(R Z3050 u124 124),(R Z6951 u104 104)⟩,⟨(R u103 Z336 103),(R u93 Z1527 93),Z3690,Z7494⟩,⟨Z573,(R (R u103 Z2026 103) u104 104),(R (R Z5061 u15 15) u79 79),Z573⟩,⟨(R u93 Z1076 93),(R u109 (R u103 Z2410 103) 109),Z6178,(R u93 Z1076 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1407,Z3246,Z7084⟩,⟨Z406,(R u93 Z1592 93),Z3823,(R Z7528 u58 58)⟩,⟨(R Z614 u80 80),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z5224 u15 15) u79 79),(R Z614 u80 80)⟩,⟨Z1138,(R u113 Z2508 113),(R Z6502 u104 104),Z1138⟩⟩,⟨⟨(R u65 Z232 65),Z1442,Z3339,Z7211⟩,⟨Z506,(R u103 (R u100 Z1796 100) 103),Z3882,(R Z7560 u64 64)⟩,⟨(R u16 Z790 16),(R u42 Z2246 42),(R (R Z5263 u15 15) u79 79),(R u16 Z790 16)⟩,⟨(R u88 Z1235 88),(R u113 Z2708 113),Z6633,(R u88 Z1235 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u88 Z1251 88) u120 120),(R (R Z2781 u120 120) u126 126),(R Z6677 u58 58)⟩,⟨Z262,(R (R Z1464 u84 84) u124 124),Z3380,Z7285⟩,⟨(R Z511 u106 106),(R u100 Z1853 100),Z4757,(R Z7702 u58 58)⟩,⟨(R u16 Z795 16),(R u60 Z2261 60),(R (R Z5284 u15 15) u79 79),(R u16 Z795 16)⟩⟩,⟨⟨(R u1 Z44 1),Z1344,(R (R (R Z2998 u106 106) u124 124) u126 126),Z6876⟩,⟨Z295,(R u93 Z1498 93),Z3632,Z7368⟩,⟨Z562,Z1943,(R (R Z4923 u15 15) u79 79),(R (R Z7847 u58 58) u64 64)⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 Z2321 109),Z6034,(R (R Z986 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z101 1),Z1389,(R (R u60 (R Z3075 u58 58) 60) u64 64),Z6957⟩,⟨Z357,(R u93 Z1534 93),Z3715,Z7512⟩,⟨Z593,(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R (R Z5069 u15 15) u56 56) u79 79) u120 120),Z593⟩,⟨(R Z1117 u24 24),Z2435,Z6288,(R Z1117 u24 24)⟩⟩,⟨⟨(R u20 Z158 20),(R u20 Z1418 20),(R (R (R Z3311 u120 120) u124 124) u126 126),Z7090⟩,⟨(R u65 Z446 65),(R u88 Z1643 88),Z3866,(R Z7536 u58 58)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2212,(R (R Z5238 u15 15) u79 79),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1177 88),(R u113 Z2555 113),Z6536,(R u88 Z1177 88)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u29 Z1255 29),Z2787,(R Z6685 u64 64)⟩,⟨Z273,(R u29 Z1473 29),Z3458,Z7311⟩,⟨(R Z534 u15 15),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z4770 u15 15) u79 79),Z7725⟩,⟨(R (R Z908 u17 17) u50 50),(R u100 Z2286 100),(R (R (R (R Z5309 u15 15) u56 56) u79 79) u120 120),(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u65 Z65 65),Z1348,(R u60 Z3009 60),Z6927⟩,⟨Z299,(R u62 (R u29 Z1504 29) 62),Z3641,Z7381⟩,⟨(R u16 Z566 16),Z1969,(R (R Z4932 u15 15) u79 79),(R u16 Z566 16)⟩,⟨(R u52 (R u20 Z998 20) 52),(R u109 Z2357 109),(R Z6070 u104 104),(R u52 (R u20 Z998 20) 52)⟩⟩,⟨⟨(R u65 Z115 65),Z1394,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7029⟩,⟨(R u16 Z368 16),(R u29 Z1557 29),Z3739,Z7518⟩,⟨Z600,(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R Z5210 u15 15) u79 79),Z600⟩,⟨(R u88 Z1125 88),Z2473,(R Z6372 u104 104),(R u88 Z1125 88)⟩⟩,⟨⟨(R u100 Z182 100),(R u60 Z1426 60),Z3317,Z7165⟩,⟨(R u42 Z478 42),(R Z1655 u80 80),Z3875,(R Z7541 u104 104)⟩,⟨(R Z696 u46 46),Z2237,(R (R Z5247 u15 15) u79 79),(R Z696 u46 46)⟩,⟨(R u88 Z1181 88),(R u113 Z2612 113),Z6564,(R u88 Z1181 88)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u93 Z1292 93),(R u113 Z2921 113),Z6734⟩,⟨Z282,(R (R u29 Z1483 29) u61 61),Z3531,(R Z7319 u64 64)⟩,⟨Z541,(R u109 (R u103 Z1911 103) 109),(R (R Z4778 u15 15) u79 79),Z7789⟩,⟨(R (R Z933 u81 81) u84 84),(R u109 Z2313 109),Z5980,(R (R Z933 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z70 65),Z1356,(R Z3047 u124 124),Z6948⟩,⟨(R (R Z325 u15 15) u39 39),(R u29 Z1508 29),Z3647,Z7491⟩,⟨(R u16 Z570 16),(R u103 Z2022 103),(R (R Z5058 u15 15) u79 79),(R u16 Z570 16)⟩,⟨(R u52 (R u20 Z1009 20) 52),(R u45 Z2385 45),Z6096,(R u52 (R u20 Z1009 20) 52)⟩⟩,⟨⟨(R u65 Z125 65),Z1403,(R (R Z3235 u61 61) u64 64),Z7055⟩,⟨(R u88 Z385 88),(R u93 Z1581 93),Z3762,Z7522⟩,⟨Z611,(R u109 Z2122 109),(R (R (R (R Z5218 u15 15) u56 56) u79 79) u120 120),Z611⟩,⟨(R u88 Z1135 88),(R (R Z2487 u80 80) u104 104),Z6430,(R u88 Z1135 88)⟩⟩,⟨⟨(R u65 Z221 65),(R u60 Z1432 60),Z3327,Z7206⟩,⟨Z497,Z1765,Z3879,(R (R Z7545 u64 64) u104 104)⟩,⟨(R Z721 u80 80),Z2242,(R (R Z5257 u15 15) u79 79),(R Z721 u80 80)⟩,⟨Z1200,(R u113 Z2616 113),(R (R Z6620 u58 58) u104 104),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1330 u58 58),(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6778 u64 64)⟩,⟨Z290,(R u93 Z1488 93),Z3613,Z7351⟩,⟨Z548,Z1930,(R (R Z4845 u56 56) u120 120),(R (R (R Z7816 u58 58) u64 64) u104 104)⟩,⟨(R (R Z962 u17 17) u51 51),(R u109 Z2317 109),Z5996,(R (R Z962 u17 17) u51 51)⟩⟩,⟨⟨(R u1 Z91 1),Z1360,(R u60 (R u52 Z3060 52) 60),Z6952⟩,⟨(R u103 Z342 103),(R u93 Z1528 93),Z3691,Z7496⟩,⟨Z574,(R (R u103 Z2027 103) u104 104),(R (R Z5062 u15 15) u79 79),Z574⟩,⟨(R u93 Z1082 93),(R u109 Z2411 109),(R Z6202 u104 104),(R u93 Z1082 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1408,Z3260,Z7085⟩,⟨(R u1 Z408 1),(R u93 Z1594 93),Z3830,Z7529⟩,⟨(R Z616 u80 80),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z5229 u15 15) u79 79),(R Z616 u80 80)⟩,⟨Z1140,(R u113 Z2512 113),(R Z6504 u104 104),Z1140⟩⟩,⟨⟨(R u65 Z233 65),Z1445,Z3351,(R Z7212 u58 58)⟩,⟨(R Z507 u106 106),(R u103 (R u100 Z1797 100) 103),Z3883,Z7583⟩,⟨(R u16 Z791 16),(R u60 Z2248 60),(R (R (R (R Z5264 u15 15) u56 56) u79 79) u120 120),(R u16 Z791 16)⟩,⟨(R u88 Z1241 88),(R u113 Z2720 113),Z6634,(R u88 Z1241 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12766 ok12766)
