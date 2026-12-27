import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369915805712) (lf 8560181044298291658772) (lf 57349)) (node (lf 127555161366664) (lf 864790088797028368) (lf 127555161366664) (lf 127555161366664)) (node (lf 128107132035209) (lf 9298167915131978907694) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 1130531059885998102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 40133315338245) (lf 1144021518340046878) (lf 7674737337554715590692) (lf 40133315338245)) (node (lf 105564995961004) (lf 7379472335485979164702) (lf 105564995961004) (lf 105564995961004)) (node (lf 15034097864) (lf 9371954895824997842998) (lf 15034097864) (lf 15034097864)) (node (lf 1007731) (lf 138004547862584) (lf 1007731) (lf 1007731))) (node (node (lf 10035389073414974177288) (lf 918834390481076278) (lf 140753058463800) (lf 10035389073414974177288)) (node (lf 1564843) (lf 9297933724652820332584) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 138552156323916) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 74770549096456) (lf 3326231) (lf 3326231))) (node (node (lf 1288063580368977934) (lf 15033720928) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 614467) (lf 7527136367765052981292) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130484879725854732) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 675618013189423118) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 112155286855696) (lf 882787994900414486) (lf 1335435)) (node (lf 11068316684945203691532) (lf 1144014369366392848) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 9371810779537410097204) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 1130531060825522212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5033271307) (lf 1116985077504344104) (lf 17181311014) (lf 5033271307)) (node (lf 11363464596172608782372) (lf 9371729702649489375262) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1761367) (lf 9371864829330008408128) (lf 1761367) (lf 1761367)) (node (lf 14093884496544365527102) (lf 936857584546742342) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5704687637) (lf 954868685058244672) (lf 5704687637) (lf 5704687637)) (node (lf 499765) (lf 8265006128515753967656) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 9298276022413756923988) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 1153029265873731592) (lf 3309861) (lf 3309861))) (node (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 116559775957036) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 140747891376140) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 1071934784022036494) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 139651063988240) (lf 8707745990788493377558) (lf 9463472261)) (node (lf 130303739076749) (lf 954875276826345488) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 9298167918430513791028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980287669) (lf 138004547862566) (lf 16980287669) (lf 16980287669))) (node (node (lf 112711552835723) (lf 1116987276527599660) (lf 1071984262045827110) (lf 112711552835723)) (node (lf 93694038668630720082395158) (lf 9371810767442782191646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272585) (lf 139650862661696) (lf 6510272585) (lf 6510272585)) (node (lf 1157564759124213952) (lf 140754334384208) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10671546515) (lf 918844288233209928) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 8265105207707556298792) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 138555109113976) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 6051207673089068548108) (lf 3424565) (lf 3424565))) (node (node (lf 99517413499013) (lf 774711497837576208) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 7822230230848925761582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892551) (lf 1062934733740933134) (lf 1892551) (lf 1892551)) (node (lf 3178857) (lf 1153049057485979662) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543626759) (lf 954870333990141982) (lf 96768029556772) (lf 1543626759)) (node (lf 131403519221931) (lf 16912449552) (lf 131403519221931) (lf 131403519221931)) (node (lf 12322920488879407054862) (lf 7822338321638029361206) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15503909047) (lf 129754184507500) (lf 15503909047) (lf 15503909047))) (node (node (lf 2080497675) (lf 819754092724666420) (lf 1071971072335528016) (lf 2080497675)) (node (lf 11511308769138242404392) (lf 117658348077086) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1007709) (lf 139651399532616) (lf 1007709) (lf 1007709)) (node (lf 3383707) (lf 6051171642093026263048) (lf 3383707) (lf 3383707))) (node (node (lf 1237141) (lf 963886881576763476) (lf 1237141) (lf 1237141)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 137997836550152) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375425) (lf 1062926485121597452) (lf 3375425) (lf 3375425))) (node (node (lf 57727112241189) (lf 954857684640038928) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028805) (lf 109962840309806) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 1062934734143586324) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3219847) (lf 936830091722539028) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 95668450738192) (lf 8707908119275567382548) (lf 548871)) (node (lf 3020251147) (lf 1008905279020367888) (lf 3020251147) (lf 3020251147)) (node (lf 1044945627757707400) (lf 139649654702126) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 137999715450916) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9740205152082650513412) (lf 810740302842593320) (lf 1153030367264423972) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 7527172407557188288576) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 17181925432) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 963877534855512118) (lf 8560226106682844512324) (lf 1204243)) (node (lf 1466523) (lf 95668786282536) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 9372081008709192351820) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 140746615472136) (lf 3473693) (lf 3473693))) (node (node (lf 10671546511) (lf 1135030259721961507) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 96766419492876) (lf 7315726437) (lf 7315726437)) (node (lf 3457357) (lf 738668407972724750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 117653516083216) (lf 1062931982679588886) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 1008911876090232848) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 7822338320538517733428) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663150) (lf 140754334023716) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13624254603) (lf 783720904101576748) (lf 129749620293670) (lf 13624254603)) (node (lf 12148170917) (lf 98966650126366) (lf 12148170917) (lf 12148170917)) (node (lf 5839052823) (lf 9150539929242110165056) (lf 5839052823) (lf 5839052823)) (node (lf 141304359002337) (lf 1062958374113345606) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 117110136283283) (lf 1008911880586788928) (lf 117110136283283) (lf 117110136283283)) (node (lf 1024061) (lf 7896107275837910876200) (lf 1024061) (lf 1024061)) (node (lf 1826911) (lf 9150593984532266614870) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8560226073697495678984) (lf 3260711) (lf 3260711))) (node (node (lf 29140078370853) (lf 1144052856904466556) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 9150548925446248644652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 738668412469018638) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 882783596854050830) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 783715955963707422) (lf 1153030366324899862) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1144026463994478608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 139650057355316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138555109834932) (lf 17181925414) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 918828891447050372) (lf 819750800632234030) (lf 114361021104184) (lf 918828891447050372)) (node (lf 104465887019158) (lf 7822338308443889827870) (lf 104465887019158) (lf 104465887019158)) (node (lf 8120967253) (lf 9150503904843137646664) (lf 8120967253) (lf 8120967253)) (node (lf 3195139) (lf 1130534363923857512) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 1117002671837872200) (lf 12282224791) (lf 12282224791)) (node (lf 4228243487) (lf 9150593959243499175976) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 698134917183275016) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 738667308461096972) (lf 3424567) (lf 3424567))) (node (node (lf 8412490009117514285188) (lf 900812289282998288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 7379517380278345973806) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 698140415546802196) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342697) (lf 7231799298206673846292) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764917767) (lf 1008895937332641822) (lf 1044931881579905060) (lf 4764917767)) (node (lf 131404458745999) (lf 1144052852273938448) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 9298077847537477845046) (lf 6510223433) (lf 6510223433)) (node (lf 136354878636214) (lf 17181311131) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 96217938911367) (lf 954862087988478004) (lf 140753461706862) (lf 96217938911367)) (node (lf 1007677) (lf 9150593953745941037086) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 8265096220299510841420) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 7674485120582419595272) (lf 3293449) (lf 3293449))) (node (node (lf 10067542152) (lf 1117009268907638868) (lf 10067542152) (lf 10067542152)) (node (lf 1441187619047702584) (lf 7896017206044386557996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 1130512367248523272) (lf 827427) (lf 827427)) (node (lf 3506497) (lf 8560172032700990390284) (lf 3506497) (lf 3506497))) (node (node (lf 31338833158153) (lf 1144008871808172048) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436416009) (lf 112161863598126) (lf 5436416009) (lf 5436416009)) (node (lf 7315742763) (lf 140754333892628) (lf 7315742763) (lf 7315742763)) (node (lf 3441021) (lf 882802293920530452) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 105564055535632) (lf 738672806019235862) (lf 1204357)) (node (lf 11745452171) (lf 900819985864507408) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 8264961099116549947444) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 90168208326692) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13490004103) (lf 900812295390167080) (lf 1153035864822644772) (lf 13490004103)) (node (lf 12148170899) (lf 6641611579735509680158) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 9150485886046581620800) (lf 1744981) (lf 1744981)) (node (lf 14020088513050138345532) (lf 1130517868833275972) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013723795) (lf 1116992774085738550) (lf 1153035867104346182) (lf 12013723795)) (node (lf 2056347) (lf 98967321215016) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 9371909876321398472788) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 1071953477465128968) (lf 3408159) (lf 3408159))) (node (node (lf 1843359) (lf 1144037461594194016) (lf 1843359) (lf 1843359)) (node (lf 97926090784102505085681668) (lf 9371846803936382615596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 882790748511567884) (lf 7315693605) (lf 7315693605)) (node (lf 3457359) (lf 8560027918612425900046) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 548880) (lf 882802294054748182) (lf 2483101701)) (node (lf 103915728511141) (lf 1144019866924613648) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 9371864822732938641460) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582629) (lf 16844783654) (lf 16980582629) (lf 16980582629))) (node (node (lf 1155085) (lf 900814494413422636) (lf 1071964470836232230) (lf 1155085)) (node (lf 12685058197) (lf 7896026205547059920926) (lf 12685058197) (lf 12685058197)) (node (lf 14430134423) (lf 117660629778496) (lf 14430134423) (lf 14430134423)) (node (lf 141304358772929) (lf 140750777180230) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 9371846801737359360040) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 139652339056726) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 792711609138135052) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 819741997224149008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 85221681070094) (lf 7449927751) (lf 7449927751)) (node (lf 3408225) (lf 140747018272782) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 819741998096760862) (lf 1153052356557783062) (lf 13221666949)) (node (lf 25841409253391) (lf 1135023662652096528) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436399631) (lf 7527136373262611120182) (lf 5436399631) (lf 5436399631)) (node (lf 17114800343) (lf 107763951951940) (lf 17114800343) (lf 17114800343))) (node (node (lf 1171471) (lf 963865983540641827) (lf 17181311032) (lf 1171471)) (node (lf 35737953558569) (lf 9150503881753393463326) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054145634376) (lf 8265096218100487585864) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3293443) (lf 1130534364192292972) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 1008918473160097859) (lf 14429905047) (lf 14429905047)) (node (lf 12953575599) (lf 138549740404776) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 1130484879457419272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309881) (lf 96766418796556) (lf 3309881) (lf 3309881))) (node (node (lf 30239724199943) (lf 11274616848) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 100067235512366) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 96767426330644) (lf 136904835915977) (lf 136904835915977)) (node (lf 3285391) (lf 792723704303091732) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 891802890870915108) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 7379454321087469649950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 9298113876334496874550) (lf 44535388905489) (lf 44535388905489)) (node (lf 206716307046456) (lf 108862053597240) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 95668115988618) (lf 1008913530995081268) (lf 1071964470836232248) (lf 95668115988618)) (node (lf 417835) (lf 139648580960286) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 8265105227498765598796) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 1153003977105915912) (lf 3408145) (lf 3408145))) (node (node (lf 4093812749) (lf 1008923977362178134) (lf 4093812749) (lf 4093812749)) (node (lf 12953575601) (lf 9371756731943835041836) (lf 12953575601) (lf 12953575601)) (node (lf 106994141370981130044981282) (lf 1130531058946473992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 1153035863212032012) (lf 3195205) (lf 3195205))) (node (node (lf 97318121808009) (lf 918829986595848208) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 9150539919346505515054) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 137998775926806) (lf 16040943819) (lf 16040943819)) (node (lf 3359103) (lf 882786895388934164) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 109955995164688) (lf 8560027923010472411158) (lf 1204359)) (node (lf 1417261) (lf 1008906378532012048) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 7379562419573154644020) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999))) (node (node (lf 13490266249) (lf 954855490918711336) (lf 107763951239206) (lf 13490266249)) (node (lf 31339638579237) (lf 8264925058224903012382) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916741) (lf 8265060184905422045248) (lf 14295916741) (lf 14295916741)) (node (lf 9445872513899808129212) (lf 1130533261996294212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3556941843) (lf 900825489529700416) (lf 1153049061915164752) (lf 3556941843)) (node (lf 4362575917) (lf 8264961092519480180776) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 9371954912317672259668) (lf 1024093) (lf 1024093)) (node (lf 3522847) (lf 140746615619592) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 112161729380396) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1130517865075179532) (lf 15638241477) (lf 15638241477)) (node (lf 3211609) (lf 882783596853903374) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 138546787147792) (lf 882787994900561942) (lf 4630618117)) (node (lf 130304812916909) (lf 13422362640) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960662733) (lf 117659824472116) (lf 130306960662733) (lf 130306960662733)) (node (lf 16711983285) (lf 138001997414438) (lf 16711983285) (lf 16711983285))) (node (node (lf 5167521805) (lf 963864889196724268) (lf 140750776483878) (lf 5167521805)) (node (lf 31339772796967) (lf 7527136360068471586846) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 9298167925027583557696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956119745) (lf 1062963871671484496) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 47832447049751) (lf 1135014321366990912) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 9298077839840896450600) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 139653010145376) (lf 1040479) (lf 1040479)) (node (lf 3457327) (lf 666609713215078412) (lf 3457327) (lf 3457327))) (node (node (lf 95119098552453) (lf 10603446288) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 139649520484396) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 1130512367651176462) (lf 1908967) (lf 1908967)) (node (lf 3539297) (lf 8560181040999756775438) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 918821190502998046) (lf 891802890870767652) (lf 1006706695)) (node (lf 61026049777679) (lf 15033171984) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449698319) (lf 109963377180726) (lf 7449698319) (lf 7449698319)) (node (lf 16711868599) (lf 114361021718608) (lf 16711868599) (lf 16711868599))) (node (node (lf 25840603766799) (lf 13087653934) (lf 1044943977013116998) (lf 25840603766799)) (node (lf 66524816023605) (lf 9150539910550412492830) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248956256328) (lf 9150548940839411433544) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3449251) (lf 630578717172793352) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488007) (lf 1135019267223158860) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292319) (lf 7822203208151649861676) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 137997836402696) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473723) (lf 936845488912203788) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 810742494416699408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 7527136368864564609070) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 1130511268542185492) (lf 128108474212521) (lf 128108474212521)) (node (lf 3252619) (lf 8560027921910960783380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 891795199122014343) (lf 1134993975838007326) (lf 7305793448880598712356) (lf 891795199122014343)) (node (lf 106114751783085) (lf 9150341752166807830558) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734856) (lf 9371909859828724056118) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249018089) (lf 138002668585016) (lf 17249018089) (lf 17249018089))) (node (node (lf 44531361898509) (lf 1135006073083625524) (lf 140750776483896) (lf 44531361898509)) (node (lf 1548459) (lf 6715389554328785485864) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9150593979034708475980) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 7674584199774221926408) (lf 3277077) (lf 3277077))) (node (node (lf 156136825651220) (lf 1135024764781297750) (lf 156136825651220) (lf 156136825651220)) (node (lf 17248559281) (lf 100067101294636) (lf 17248559281) (lf 17248559281)) (node (lf 1876131) (lf 140747891343368) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 7674512145478718750734) (lf 3342661) (lf 3342661))) (node (node (lf 96768365985928) (lf 1116988373152940048) (lf 96768365985928) (lf 96768365985928)) (node (lf 128106595147913) (lf 9298122879135705120814) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 137998776074262) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3506559) (lf 140747420925972) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 107213658325008) (lf 1153030366190682132) (lf 155653)) (node (lf 1044931881915941000) (lf 900818886352863248) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1044949476249747652) (lf 9371954891426951331886) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307900154029) (lf 1062934734277804054) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9740061023700435124228) (lf 774711505823563816) (lf 8560181053094384680996) (lf 9740061023700435124228)) (node (lf 105564995961000) (lf 7527046288075924013086) (lf 105564995961000) (lf 105564995961000)) (node (lf 123159329734856) (lf 136351656640566) (lf 123159329734856) (lf 123159329734856)) (node (lf 2072827) (lf 138004682096696) (lf 2072827) (lf 2072827))) (node (node (lf 1225023080250851340) (lf 954863187500105782) (lf 7674737355146901635140) (lf 1225023080250851340)) (node (lf 1564827) (lf 9371720700947792756776) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 139651667968076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 891787497707978760) (lf 3375389) (lf 3375389))) (node (node (lf 1288081172555022350) (lf 15033172035) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 680003) (lf 7822284272944942678060) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 738675560435449868) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 1153003977508569102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 112163272884240) (lf 891795194289373206) (lf 1597579)) (node (lf 11068532865973856059404) (lf 900825483422728208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 9150485879449511854132) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663206) (lf 1062939682415673380) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5033287691) (lf 1134999476013858856) (lf 108856349229094) (lf 5033287691)) (node (lf 11363464596172608782356) (lf 7084360459103108497438) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5839151175) (lf 7896161332227578953792) (lf 5839151175) (lf 5839151175)) (node (lf 17249067247) (lf 1130517868967493702) (lf 17249067247) (lf 17249067247))) (node (node (lf 10182981059645083369476) (lf 963875884313002048) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107765) (lf 105564391079976) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 9372062998708729348180) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 7674737322161552801800) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 1135043458626453624) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 9150539918246993887276) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876165) (lf 140754333827084) (lf 1876165) (lf 1876165)) (node (lf 3391835) (lf 96766553161742) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 756694358199435294) (lf 1153029266813255702) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 13690830864) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 9371954894725486215220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15369674933) (lf 130852286480422) (lf 15369674933) (lf 15369674933))) (node (node (lf 112711552835717) (lf 1135001675037114412) (lf 140753058463782) (lf 112711552835717)) (node (lf 11437260579666835947558) (lf 7896107270340352737310) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8120967255) (lf 9372081002112122585152) (lf 8120967255) (lf 8120967255)) (node (lf 1157564758855778496) (lf 1062977065811017832) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12282159251) (lf 954873077803057187) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 9298122875837170237480) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 139654620758136) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 792716007184711692) (lf 3506485) (lf 3506485))) (node (node (lf 125906229502117) (lf 783718697226534928) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 7896017207143898185774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1130533258372415502) (lf 1908841) (lf 1908841)) (node (lf 3211625) (lf 6051207677487115059220) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617368583) (lf 963859941058854942) (lf 882802294994272292) (lf 2617368583)) (node (lf 105015240155279) (lf 17046683664) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 8265060179407863906358) (lf 1712209) (lf 1712209)) (node (lf 139654621610198) (lf 138004548419692) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 3154370575) (lf 864790095440904244) (lf 140751448440912) (lf 3154370575)) (node (lf 11511308769138242388008) (lf 9150548917749667250206) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 680011) (lf 9298276015816687157320) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 639585916427550728) (lf 3178761) (lf 3178761))) (node (node (lf 10134659209) (lf 1008922877850550356) (lf 10134659209) (lf 10134659209)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 882790748243132424) (lf 843877) (lf 843877)) (node (lf 3408193) (lf 140746884055052) (lf 3408193) (lf 3408193))) (node (node (lf 31338833174537) (lf 11543085072) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899512329) (lf 9150485876150976970798) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129196200) (lf 1130533258775068692) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375485) (lf 1044916484390043668) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 95662008287248) (lf 1153049057888632852) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 12080021520) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 7084369478396991160372) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 96768030367780) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9740205152083120300038) (lf 819747502097350696) (lf 8560226089090658467876) (lf 9740205152083120300038)) (node (lf 3691405331) (lf 9150359766565317345310) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 7822320312737077985344) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065690716) (lf 891820488761327684) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 1153035866970128452) (lf 1543675923)) (node (lf 2056371) (lf 9150368779262130241576) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 8265105231896812109908) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 96766150508552) (lf 3490077) (lf 3490077))) (node (node (lf 12819095695) (lf 1135030262339436640) (lf 12819095695) (lf 12819095695)) (node (lf 1728707) (lf 9371810775139363586092) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 138000521592844) (lf 7047258181) (lf 7047258181)) (node (lf 3539277) (lf 7231862345302922264590) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1089541) (lf 123156241842192) (lf 1071939182068547606) (lf 1089541)) (node (lf 95119232770189) (lf 12885426192) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 8265060178308352278580) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017630382) (lf 11812429862) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11476787339) (lf 810742501865848876) (lf 17180327974) (lf 11476787339)) (node (lf 12148170901) (lf 9371756724247253647390) (lf 12148170901) (lf 12148170901)) (node (lf 12617996332616565440534) (lf 9298113881832055013440) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141304359002305) (lf 1130533262130511942) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12147925125) (lf 1008911876090257472) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 109962437656616) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 9371954913417183887446) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 1153035862943596552) (lf 3309863) (lf 3309863))) (node (node (lf 29140078338053) (lf 756691601501437968) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 9371909854331165917228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 85221680922638) (lf 7449944167) (lf 7449944167)) (node (lf 3539291) (lf 936826793187803150) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 810737553727979550) (lf 1153035863883120662) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1008922871206674448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 9298276004821570879540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136354744402100) (lf 11812429880) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 112161729912970) (lf 864786796906020910) (lf 127555160834104) (lf 112161729912970)) (node (lf 35737953558581) (lf 7896125284738862252062) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120868937) (lf 9298077857433082495048) (lf 8120868937) (lf 8120868937)) (node (lf 3219847) (lf 140753058881640) (lf 3219847) (lf 3219847))) (node (node (lf 14429708439) (lf 1135017070347386952) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 7305649320498383061004) (lf 3178809) (lf 3178809))) (node (node (lf 8412526037914533249156) (lf 918826688060915728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 7822239238048180518958) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 1130485979774369812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195245) (lf 8559964871516177481748) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4765048839) (lf 1008913529518686238) (lf 1062946280089419812) (lf 4765048839)) (node (lf 855780697969082510) (lf 6420223629252828135454) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436416017) (lf 8265096208204882935862) (lf 5436416017) (lf 5436416017)) (node (lf 139653413519542) (lf 17181925552) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 783713206178758790) (lf 963869287243235380) (lf 891820483057057848) (lf 783713206178758790)) (node (lf 516147) (lf 9371954882630858309662) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 116561923440716) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 8559928836122088685576) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 1135023665269669972) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 8264952087519248678956) (lf 175926223028284) (lf 175926223028284)) (node (lf 876647) (lf 936833943771676680) (lf 876647) (lf 876647)) (node (lf 3522881) (lf 7674737324360576057356) (lf 3522881) (lf 3522881))) (node (node (lf 57728185999397) (lf 819750793317302288) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 9150503890549486485550) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 738675561106538518) (lf 16040960235) (lf 16040960235)) (node (lf 3473789) (lf 891809493175287828) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 105557613084688) (lf 7231862349700968775702) (lf 1335429)) (node (lf 15772016811) (lf 918834384642424848) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 100067638165556) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930401964) (lf 137999715598372) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11342520453) (lf 900827139132686376) (lf 8707908128071660404772) (lf 11342520453)) (node (lf 12282388627) (lf 7084333437505344225310) (lf 12282388627) (lf 12282388627)) (node (lf 5704933397) (lf 9298059838636526469184) (lf 5704933397) (lf 5704933397)) (node (lf 17249050861) (lf 1044942876092203076) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161436819) (lf 1135007172595253302) (lf 1153049061244076102) (lf 14161436819)) (node (lf 9224227824150015983770) (lf 9297969753449839362088) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 123159530176596) (lf 761941) (lf 761941)) (node (lf 3440927) (lf 140749300629512) (lf 3440927) (lf 3440927))) (node (node (lf 15101075615) (lf 1144037463741677664) (lf 15101075615) (lf 15101075615)) (node (lf 97926681079912863791333380) (lf 7822338316140471222316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1130511268005314572) (lf 6778560549) (lf 6778560549)) (node (lf 3539279) (lf 8781388847497343172622) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630585349) (lf 1597456) (lf 936845489583292438) (lf 4630585349)) (node (lf 97318390243469) (lf 918844280247222288) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 116560312827956) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980582613) (lf 107762541953062) (lf 16980582613) (lf 16980582613))) (node (node (lf 1140957195) (lf 918828892922937388) (lf 140750642249766) (lf 1140957195)) (node (lf 12148056213) (lf 8264961087021922041886) (lf 12148056213) (lf 12148056213)) (node (lf 14967038151) (lf 9150548936441364922432) (lf 14967038151) (lf 14967038151)) (node (lf 141304224751841) (lf 140754334302278) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 954862087049461892) (lf 13087801408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091061) (lf 8265060171711282511912) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 9372062999808240975958) (lf 778327) (lf 778327)) (node (lf 3457325) (lf 639588116658765836) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414891845003001860) (lf 900806791724777488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5839069255) (lf 9371954890327439704108) (lf 5839069255) (lf 5839069255)) (node (lf 7449927719) (lf 137998239203342) (lf 7449927719) (lf 7449927719)) (node (lf 3473761) (lf 7674728318260832927758) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221798021) (lf 864780749256523806) (lf 96768029409316) (lf 13221798021)) (node (lf 61026049810471) (lf 1144030862041055248) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449747471) (lf 7822284278442500816950) (lf 7449747471) (lf 7449747471)) (node (lf 17114800311) (lf 138001864065092) (lf 17114800311) (lf 17114800311))) (node (node (lf 17043571204107) (lf 1008901984982138926) (lf 891820490170613828) (lf 17043571204107)) (node (lf 66524816023607) (lf 9371864810638310735902) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956272724) (lf 9150539933640156676168) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3326211) (lf 140754334613612) (lf 3326211) (lf 3326211))) (node (node (lf 100615985488019) (lf 1008918479804039244) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575583) (lf 139649252048936) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 738675560167014408) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326265) (lf 882782497342275596) (lf 3326265) (lf 3326265))) (node (node (lf 88858040197222780681601030) (lf 1116985074618007568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 9150404811357684154414) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 96766956363796) (lf 128108608430249) (lf 128108608430249)) (node (lf 3482023) (lf 738671706507608084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 1116979577060089886) (lf 936838887815708708) (lf 10134610055)) (node (lf 1071961176731410574) (lf 7822176178857304195102) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 53331750395921) (lf 9371900852629469298742) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105593) (lf 138001997414456) (lf 2105593) (lf 2105593))) (node (node (lf 95668115988614) (lf 12080930868) (lf 140750642249784) (lf 95668115988614)) (node (lf 11585104751533025017898) (lf 9298275992726942973982) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827019) (lf 117661435084876) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 738665108229881864) (lf 3457297) (lf 3457297))) (node (node (lf 6241296397) (lf 14362001475) (lf 6241296397) (lf 6241296397)) (node (lf 17248559295) (lf 7379517379178834346028) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 1062934733338279944) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 6051198666989325418510) (lf 3227973) (lf 3227973))) (node (node (lf 128104984289445) (lf 954858784151683088) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 9298113871936450363438) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 96767426347030) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3383707) (lf 936830091722686484) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 109964249595920) (lf 1153011674626949142) (lf 1335431)) (node (lf 24741897609229) (lf 12214255632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 936838892849070116) (lf 7449960495) (lf 7449960495))) (node (node (lf 900812293645844612) (lf 1008898686447255592) (lf 108863462883366) (lf 900812293645844612)) (node (lf 31339638579221) (lf 95668115193886) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832804037) (lf 112163071557696) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 1130534361507938372) (lf 2089087) (lf 2089087))) (node (node (lf 5704425491) (lf 918839888039215168) (lf 1153051260938453072) (lf 5704425491)) (node (lf 532541) (lf 100066832859176) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 136353669906516) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 7305793433487435923464) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 9150503889449974857772) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1130531059214909452) (lf 15638241445) (lf 15638241445)) (node (lf 3277145) (lf 891790796242862094) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 138551552344080) (lf 1044917583901818902) (lf 2483200005)) (node (lf 130304007577741) (lf 1117002666804314128) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 9371909858729212428340) (lf 130306155323533) (lf 130306155323533)) (node (lf 16711852213) (lf 127553751547942) (lf 16711852213) (lf 16711852213))) (node (node (lf 42334217707533) (lf 1008900885470511148) (lf 1044949469739221030) (lf 42334217707533)) (node (lf 34638441930775) (lf 7822284265248361283614) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510272597) (lf 9371954901322555981888) (lf 6510272597) (lf 6510272597)) (node (lf 1157564759124410592) (lf 1130533262801600592) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10256632915856606773254) (lf 1144019869408149568) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 7896161319033439420456) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 9298276029010826690656) (lf 778271) (lf 778271)) (node (lf 3506479) (lf 792714907673067532) (lf 3506479) (lf 3506479))) (node (node (lf 125905692598437) (lf 1116979577059786768) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 9298276000423524368428) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 936833944174329870) (lf 15638257863) (lf 15638257863)) (node (lf 3195235) (lf 8560226076996030562318) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543577607) (lf 918841536971112478) (lf 936838887815561252) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 1117015860944044048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449665551) (lf 9150485880549023481910) (lf 7449665551) (lf 7449665551)) (node (lf 17114652887) (lf 138002669371472) (lf 17114652887) (lf 17114652887))) (node (node (lf 2080514063) (lf 1135002774548742190) (lf 140750777352262) (lf 2080514063)) (node (lf 66524279119913) (lf 9298113863140357341214) (lf 66524279119913) (lf 66524279119913)) (node (lf 778333) (lf 9298122893429356281928) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 792710509358055432) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532423) (lf 1135019269370642508) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325175) (lf 95669054717996) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 96767426232328) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 140749300662284) (lf 3506491) (lf 3506491))) (node (node (lf 1384489) (lf 864785690750451728) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 7822284274044454305838) (lf 5436416069) (lf 5436416069)) (node (lf 136904835670185) (lf 1130512368053829652) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424633) (lf 81367618863124) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 1135014319085289502) (lf 7674728330355460833316) (lf 1122313)) (node (lf 106114751783081) (lf 9371702681051725103134) (lf 106114751783081) (lf 106114751783081)) (node (lf 123159329734856) (lf 123157516910646) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056315) (lf 127553751547960) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898505) (lf 1144013272338382900) (lf 1044949469739221048) (lf 44531361898505)) (node (lf 1548443) (lf 7084324435803647606824) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9298167931624653324364) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 8560027915313891016712) (lf 3162391) (lf 3162391))) (node (node (lf 156136825651212) (lf 1135024766928781398) (lf 156136825651212) (lf 156136825651212)) (node (lf 1153027620231151792) (lf 9150404810258172526636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925351) (lf 140754333794312) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 6051207674188580175886) (lf 3162439) (lf 3162439))) (node (node (lf 127555161366692) (lf 1135002771930857488) (lf 127555161366692) (lf 127555161366692)) (node (lf 128107132035269) (lf 9371909855430677545006) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845393964) (lf 1130511268676403222) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539327) (lf 8560172037099036901396) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155655) (lf 94568939094032) (lf 8560226080294565445652) (lf 155655)) (node (lf 1400875) (lf 918833285130780688) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 136351119769646) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590605) (lf 140754333909014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9740205138888510980100) (lf 783718705078321192) (lf 8707755005684329529380) (lf 9740205138888510980100)) (node (lf 105564995944616) (lf 7895981169550786134046) (lf 105564995944616) (lf 105564995944616)) (node (lf 5839167571) (lf 138550679928886) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 17181139000) (lf 2089211) (lf 2089211))) (node (node (lf 1225023080250851336) (lf 963870386754863158) (lf 8560181070686570725444) (lf 1225023080250851336)) (node (lf 2056383) (lf 6715398561528040243240) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 9298276018015710412876) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 936823494652772360) (lf 3391773) (lf 3391773))) (node (node (lf 1288081174635470870) (lf 15033983072) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1614019) (lf 105564659515436) (lf 1614019) (lf 1614019)) (node (lf 1053968771944300706) (lf 137998104838156) (lf 1053968771944300706) (lf 1053968771944300706)) (node (lf 3375437) (lf 738668406764765198) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 116559171977232) (lf 936831191234166806) (lf 1335443)) (node (lf 97318390292645) (lf 918839882200645648) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 9298059832039456702516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144045712696983726) (lf 1071946881670430756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722763) (lf 1135014319756378152) (lf 114354578456614) (lf 9597722763)) (node (lf 11363464594523139899412) (lf 7896017198347805163550) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5839151127) (lf 8265096213702441074752) (lf 5839151127) (lf 5839151127)) (node (lf 9445881521099197104318) (lf 1044943975603830854) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12147925139) (lf 963875879145463872) (lf 12147925139) (lf 12147925139)) (node (lf 499757) (lf 7527172394363048755240) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 9372081013107238862932) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 8560181037701221892104) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 1144050657881211000) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 9298113870836938735660) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876133) (lf 1130484879860072462) (lf 1876133) (lf 1876133)) (node (lf 3440987) (lf 936845489046421518) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074084997) (lf 878294296917508126) (lf 8560181045397803286550) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1117004865827602448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 136351522422836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 138555109966036) (lf 138004682096678) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 94567463469188) (lf 1144008874291871788) (lf 107763951239224) (lf 94567463469188)) (node (lf 11437260579666835947542) (lf 109961766567966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8120885321) (lf 7822338331533634011208) (lf 8120885321) (lf 8120885321)) (node (lf 1157563659344150720) (lf 1062977063663534184) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 14429642899) (lf 963880277192015907) (lf 14429642899) (lf 14429642899)) (node (lf 4228309023) (lf 9371909852132142661672) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 139654889193596) (lf 17114587351) (lf 17114587351)) (node (lf 3359031) (lf 738667307253137420) (lf 3359031) (lf 3359031))) (node (node (lf 6641602578041397330052) (lf 810740295393411088) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 8264952088618760306734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004680) (lf 140747891392526) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260777) (lf 675621310516346900) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4764852231) (lf 963857187447791646) (lf 891809494249029668) (lf 4764852231)) (node (lf 131404458762415) (lf 1135043453861691408) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510223437) (lf 112162400469046) (lf 6510223437) (lf 6510223437)) (node (lf 139654621610166) (lf 130853696135278) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 81604190059559036492267526) (lf 864790088998453300) (lf 140753059053672) (lf 81604190059559036492267526)) (node (lf 516157) (lf 9371909846634584522782) (lf 516157) (lf 516157)) (node (lf 12765696389844770111562) (lf 9372062992111659581512) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3211529) (lf 792711608869699592) (lf 3211529) (lf 3211529))) (node (node (lf 1237129) (lf 14227767363) (lf 1237129) (lf 1237129)) (node (lf 1441187619047702584) (lf 7527082324569524437036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 1130511267736879112) (lf 876645) (lf 876645)) (node (lf 3440961) (lf 7305793435686459179020) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999399) (lf 1116987273641295888) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 9371846805035894243374) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020815994978472) (lf 1130534358286712852) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391869) (lf 1062930883167961108) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 98966985670672) (lf 738672804811276310) (lf 1106053)) (node (lf 11611234443) (lf 1116991671687872528) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 7379517383576880857140) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598604) (lf 138000521789476) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9740205152083120300036) (lf 864783491727163427) (lf 8707800041680603316260) (lf 9740205152083120300036)) (node (lf 7717969971) (lf 9297933719155262193694) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 7896107289032050409536) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065690684) (lf 1130512371275055172) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10134659219) (lf 1008913531129298998) (lf 1153049061109858372) (lf 10134659219)) (node (lf 1400987) (lf 9371729708147047514152) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 117661971955796) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 936845488643768328) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140077751713934) (lf 1135030259721961539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 7822320301741961707564) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 85221546852364) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 7305649321597894688782) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 123158389325840) (lf 140747554996246) (lf 872488965)) (node (lf 130303739125925) (lf 1116998268757737488) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 112162266251316) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 16845766694) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 819749701120606252) (lf 1044942872669356070) (lf 13624270987)) (node (lf 103915996881045) (lf 7084369466302363254814) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134471) (lf 9371900858127027437632) (lf 14430134471) (lf 14430134471)) (node (lf 141304358969569) (lf 1071965573368102982) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 14295408773) (lf 1008913531800387648) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 9150485872852442087464) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 136353804124246) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 1153049057083326472) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 774706000279355408) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 123156845821996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 96767426281486) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 1044913185855307790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 810734798842003486) (lf 8707908120375079010326) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 14227767312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747531) (lf 9372080995515052818484) (lf 7449747531) (lf 7449747531)) (node (lf 138553767657652) (lf 11812167736) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 918828891447050372) (lf 918829992434565166) (lf 129754184122424) (lf 918828891447050372)) (node (lf 31339772813353) (lf 8265060166213724373022) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967241) (lf 9371864833728054919240) (lf 8120967241) (lf 8120967241)) (node (lf 3260675) (lf 140754334580840) (lf 3260675) (lf 3260675))) (node (node (lf 12282159239) (lf 1008918473160097827) (lf 12282159239) (lf 12282159239)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 6510338129) (lf 698136016694919176) (lf 6510338129) (lf 6510338129)) (node (lf 3211577) (lf 7674584201973245181964) (lf 3211577) (lf 3211577))) (node (node (lf 8412526040113556504708) (lf 954855485616750608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 7896026214343152943150) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 85222083575828) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3244397) (lf 1153003977911222292) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 140749300858916) (lf 9597689991)) (node (lf 1071961176731410602) (lf 6715371534432717832222) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 6510223377) (lf 116560447045686) (lf 6510223377) (lf 6510223377)) (node (lf 2039929) (lf 107762541953080) (lf 2039929) (lf 2039929))) (node (node (lf 86871016292486) (lf 963877534721294388) (lf 936856480001851448) (lf 86871016292486)) (node (lf 516139) (lf 136350046027806) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 9150539935839179931724) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 675614713446580232) (lf 3244301) (lf 3244301))) (node (node (lf 1269907) (lf 1135023667417153620) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 98967589650476) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 1130517864806744072) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 864786790262095888) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 8265096203806836424750) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 1130493676490096662) (lf 15906726091) (lf 15906726091)) (node (lf 3506557) (lf 936845489449074708) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 109955994902544) (lf 7305649325995941199894) (lf 1597573)) (node (lf 15771984011) (lf 954863182198259728) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 9297978767246163886132) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 1130511269615927332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13490004101) (lf 918826693899681832) (lf 1153049058962374692) (lf 13490004101)) (node (lf 819754100241744018) (lf 7379481342685233922078) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 46734814781461) (lf 9371846814931498893376) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249050813) (lf 1130531062973005892) (lf 17249050813) (lf 17249050813))) (node (node (lf 7748434236364146507923) (lf 1135014320695902262) (lf 8707908152260916215888) (lf 7748434236364146507923)) (node (lf 1548349) (lf 7379517376979811090472) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9150593983432754987092) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 936823494652919816) (lf 3473695) (lf 3473695))) (node (node (lf 1843393) (lf 16644333688) (lf 1843393) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 7896125292435443646508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1130512367516958732) (lf 15906709733) (lf 15906709733)) (node (lf 3424599) (lf 96766553014286) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 136347495456784) (lf 1044931880640380950) (lf 1409392645)) (node (lf 130304007577765) (lf 954873077803057168) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 9150539922645040398388) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980582581) (lf 138001863180326) (lf 16980582581) (lf 16980582581))) (node (node (lf 1140957189) (lf 918841537910636588) (lf 936857579513495590) (lf 1140957189)) (node (lf 846776247694688404) (lf 100066161770526) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976533143) (lf 123158187999296) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224751809) (lf 1044949473161969744) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 112161460944936) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 136354475212896) (lf 8523604055) (lf 8523604055)) (node (lf 3359023) (lf 7674485122781442850828) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044026257412) (lf 918821190502694928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 136350985551916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 882790748645785614) (lf 6912794663) (lf 6912794663)) (node (lf 3490145) (lf 8560172033800502018062) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7231862348606289805445) (lf 900809546275553310) (lf 90163711885348) (lf 7231862348606289805445)) (node (lf 34637770711055) (lf 14362001424) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449698375) (lf 8265006136212335362102) (lf 7449698375) (lf 7449698375)) (node (lf 16711999703) (lf 108863463579718) (lf 16711999703) (lf 16711999703))) (node (node (lf 25839664226315) (lf 1008913530592428078) (lf 936856486444400708) (lf 25839664226315)) (node (lf 66524279136297) (lf 7896161313535881281566) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549304248285167688) (lf 9298113886230101524552) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3350935) (lf 140754334629998) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532435) (lf 13691543628) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114341567) (lf 9298275998224501112872) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 1130493675550572552) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 936825693676027916) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 1134999473395925008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 9371765740242601426990) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 85222083723284) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359091) (lf 7305649324896429572116) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13355835527) (lf 1116999920575774750) (lf 1044925280483213348) (lf 13355835527)) (node (lf 1071961176664260750) (lf 8264898036627138740254) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750363153) (lf 8265105215404137693238) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040041) (lf 114359611818040) (lf 2040041) (lf 2040041))) (node (node (lf 783713206178758790) (lf 12080144436) (lf 1044943972181000248) (lf 783713206178758790)) (node (lf 1564861) (lf 9372062969021915398174) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 9371909871923351961676) (lf 2056415) (lf 2056415)) (node (lf 3490065) (lf 792723703497785352) (lf 3490065) (lf 3490065))) (node (node (lf 156134677839884) (lf 14362894422) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559217) (lf 7822239236948668891180) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 1130533257969762312) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 792714907807285262) (lf 3260741) (lf 3260741))) (node (node (lf 128104447385737) (lf 1008901980485435408) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 9371900848231422787630) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 138000521674774) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 1044916484390191124) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597575) (lf 112155286593552) (lf 96767089885206) (lf 1597575)) (node (lf 59926403964965) (lf 1116992771199516688) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 105565196386356) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 1130517866685792292) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 1008913530189774888) (lf 114361021104166) (lf 1138699)) (node (lf 29140480991253) (lf 9150368773764572102686) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295802005) (lf 9150503900445091135552) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884832075838) (lf 140750642962500) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 3556941829) (lf 918839882200670272) (lf 1153052360450097232) (lf 3556941829)) (node (lf 8389140541) (lf 9371765736944066543656) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 138552693194836) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 7674728314962298044424) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 16913031292) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 9371864818334892130348) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941733) (lf 1062934733606715404) (lf 1941733) (lf 1941733)) (node (lf 3293529) (lf 936826793187655694) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630683653) (lf 139648916504592) (lf 140747555143702) (lf 4630683653)) (node (lf 103915460010125) (lf 1135017065582231568) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 123157382692916) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980418773) (lf 138004279394342) (lf 16980418773) (lf 16980418773))) (node (node (lf 5167751181) (lf 11544059948) (lf 1071971067906097190) (lf 5167751181)) (node (lf 31339772698647) (lf 105563719991326) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 136352327729216) (lf 5839167561) (lf 5839167561)) (node (lf 1157564759124410560) (lf 1130534362313244752) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10256777031044682629126) (lf 1144019866924638272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592303) (lf 116559507521576) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 9372063005305799114848) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 666609714423037964) (lf 3375413) (lf 3375413))) (node (node (lf 99517145063557) (lf 1134993975837704208) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789314) (lf 9372062976718496792620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1958119) (lf 1044920335231418382) (lf 1958119) (lf 1958119)) (node (lf 3228003) (lf 8707800029585975410702) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617319431) (lf 954852741804097566) (lf 1044925280483065892) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 1135030259721961488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879407054918) (lf 9298059833138968330294) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114652855) (lf 127555161251944) (lf 17114652855) (lf 17114652855))) (node (node (lf 3154255887) (lf 1144009973803499566) (lf 1044949474571255888) (lf 3154255887)) (node (lf 66524816023593) (lf 9371900839435329765406) (lf 66524816023593) (lf 66524816023593)) (node (lf 761939) (lf 123158724870216) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 630578718380752904) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 1144026466477916236) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 9150368781461153497132) (lf 12819226783) (lf 12819226783)) (node (lf 17248821469) (lf 138000521560072) (lf 17248821469) (lf 17248821469)) (node (lf 3522875) (lf 882782497342423052) (lf 3522875) (lf 3522875))) (node (node (lf 31338833174565) (lf 900814488306286608) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 1130517865612050452) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3449251) (lf 882786895388786708) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541129293831) (lf 1144003926154002462) (lf 8560172045895129923620) (lf 22541129293831)) (node (lf 106114751766697) (lf 6420241643651337650206) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027423944) (lf 9150593966940080570422) (lf 14027423944) (lf 14027423944)) (node (lf 1024123) (lf 138004279394360) (lf 1024123) (lf 1024123))) (node (node (lf 44531361882121) (lf 1144013269854871604) (lf 1062963868517138488) (lf 44531361882121)) (node (lf 2056381) (lf 7527046293573482151976) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9371954907919625748556) (lf 1728667) (lf 1728667)) (node (lf 3211543) (lf 1153011673687425032) (lf 3211543) (lf 3211543))) (node (node (lf 1279072875734794252) (lf 1144031966183538774) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 565315) (lf 9297978762848117375020) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 698136016963354636) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 675618011981463566) (lf 3211591) (lf 3211591))) (node (node (lf 1044931881915941000) (lf 1144009971319816208) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455598217) (lf 123156980039726) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944442740780) (lf 1130512368188047382) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 89620801110032) (lf 8707745989688981749780) (lf 89620801110032) (lf 89620801110032)))))) (node (node (node (node (node (lf 286727) (lf 94562496643088) (lf 1153035863748902932) (lf 286727)) (node (lf 3154485291) (lf 954862082686615568) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 138550143057966) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 90170355662884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79791760605864921497911300) (lf 878297596123529256) (lf 8781541981979301953572) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 139650191573046) (lf 7718232147) (lf 7718232147)) (node (lf 2056427) (lf 17180876856) (lf 2056427) (lf 2056427))) (node (node (lf 1225023080250834952) (lf 963870381587324982) (lf 1153030369411907652) (lf 1225023080250834952)) (node (lf 1466539) (lf 8264925063722461151272) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 9372062994310682837068) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 1044909887320277000) (lf 3440925) (lf 3440925))) (node (node (lf 1288081174635470862) (lf 1117015865977405536) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630403) (lf 9150449846254446313516) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 96767426265100) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 792723703900438542) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 116553870237712) (lf 1044917583901671446) (lf 1597587)) (node (lf 97318390292621) (lf 954868679756480528) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 9371846808334429126708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 140748495478820) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476770955) (lf 1144006675268616232) (lf 127550328602662) (lf 11476770955)) (node (lf 99517816152213) (lf 8264952079822667284510) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054807) (lf 116561118134336) (lf 6376054807) (lf 6376054807)) (node (lf 141304359002361) (lf 1130531063107223622) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14295408787) (lf 1008911876090232867) (lf 14295408787) (lf 14295408787)) (node (lf 8389107757) (lf 7822320299542938452008) (lf 8389107757) (lf 8389107757)) (node (lf 1135030266232471756) (lf 123159664394326) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211559) (lf 1153030365385375752) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 1144052854756982908) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 117659287601196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 738675560569667598) (lf 15369543845) (lf 15369543845)) (node (lf 3473755) (lf 140749300678670) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221568645) (lf 774708756708950046) (lf 8707754997987748134934) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1135019264605519888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 138550545711156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138555109966004) (lf 17181138982) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 112159649513604) (lf 810743601377476654) (lf 108863462883384) (lf 112159649513604)) (node (lf 12282388631) (lf 9150485867354883948574) (lf 12282388631) (lf 12282388631)) (node (lf 6510256201) (lf 7896125307828606435400) (lf 6510256201) (lf 6510256201)) (node (lf 3162371) (lf 1130533264412213352) (lf 3162371) (lf 3162371))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 8523341879) (lf 123156577386536) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 129752774959212) (lf 14967038111) (lf 14967038111)) (node (lf 3408183) (lf 792723703766220812) (lf 3408183) (lf 3408183))) (node (node (lf 8412526040113757855906) (lf 819747494782369808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 98967723868206) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004648) (lf 140754333843470) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309929) (lf 792716007721582612) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617434119) (lf 963877533244899358) (lf 936845490522816548) (lf 2617434119)) (node (lf 131403519221903) (lf 1144050653250650128) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 9150503894947532996662) (lf 5436448785) (lf 5436448785)) (node (lf 139654621479094) (lf 138004682637422) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 96217938911371) (lf 918833290969448500) (lf 140753327489132) (lf 96217938911371)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 9372081006510169096264) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 639585917635510280) (lf 3260681) (lf 3260681))) (node (node (lf 1220745) (lf 14228676692) (lf 1220745) (lf 1220745)) (node (lf 1441187619047702584) (lf 7822230229749414133804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 891797947497889800) (lf 827459) (lf 827459)) (node (lf 3473729) (lf 7674728317161321299980) (lf 3473729) (lf 3473729))) (node (node (lf 57727112241161) (lf 1135001672419213328) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047094345) (lf 8265060175009817395246) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 140747891441684) (lf 7449976939) (lf 7449976939)) (node (lf 3416479) (lf 96766955814932) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 100066497314832) (lf 792723704437309462) (lf 1138821)) (node (lf 15772000427) (lf 1144013269854748688) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 7527091336166825705524) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 90170355810340) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11342520455) (lf 864783498371137576) (lf 8781587017975575740452) (lf 11342520455)) (node (lf 12282405043) (lf 9371720695450234617886) (lf 12282405043) (lf 12282405043)) (node (lf 963886882651390098) (lf 109964048269376) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1711436586065559612) (lf 936856485035114564) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 12013707411) (lf 12215148598) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 2056363) (lf 8264952085320225423400) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 9298122900026426048596) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 1044931879700856840) (lf 3359007) (lf 3359007))) (node (node (lf 1581215) (lf 1135030264486920288) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 9298059827641410191404) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 137998104985612) (lf 7315693637) (lf 7315693637)) (node (lf 3408207) (lf 7674584203072756809742) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409359877) (lf 1335312) (lf 96767090032662) (lf 1409359877)) (node (lf 130303739125901) (lf 1135012667535654928) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 9150503893848021368884) (lf 130305886871749) (lf 130305886871749)) (node (lf 1666398940054569010) (lf 10402332710) (lf 1666398940054569010) (lf 1666398940054569010))) (node (node (lf 7453250302387237781643) (lf 864785697394393132) (lf 1062957271447273510) (lf 7453250302387237781643)) (node (lf 12685058213) (lf 7379517371482252951582) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358969537) (lf 1130534361642156102) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 14295670933) (lf 12886237248) (lf 14295670933) (lf 14295670933)) (node (lf 16980123837) (lf 9298059825442386935848) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 138552827412566) (lf 8523620447) (lf 8523620447)) (node (lf 3375405) (lf 6051171644292049518604) (lf 3375405) (lf 3375405))) (node (node (lf 88253503491431971867082756) (lf 783713199668314128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 9150593961442522431532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 138000521609230) (lf 7047274535) (lf 7047274535)) (node (lf 3375457) (lf 1071934784022183950) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 819744752982736926) (lf 1153049058022850582) (lf 11074183301)) (node (lf 1433647) (lf 1117009263874179088) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 7379562420672666271798) (lf 7449747527) (lf 7449747527)) (node (lf 17114800359) (lf 16845766712) (lf 17114800359) (lf 17114800359))) (node (node (lf 112161729912964) (lf 954858789453594670) (lf 130853695766584) (lf 112161729912964)) (node (lf 66524279136309) (lf 112160789856286) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449786155080) (lf 7896161336625625464904) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3285391) (lf 1071986464089030764) (lf 3285391) (lf 3285391))) (node (node (lf 14429642887) (lf 1008918477656555596) (lf 14429642887) (lf 14429642887)) (node (lf 12953575607) (lf 136350717116456) (lf 12953575607) (lf 12953575607)) (node (lf 6510321745) (lf 1130481580922486792) (lf 6510321745) (lf 6510321745)) (node (lf 3277113) (lf 8560027917512914272268) (lf 3277113) (lf 3277113))) (node (node (lf 30239724216359) (lf 1008898681950502928) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 8264961095818015064110) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757233557544) (lf 137998641709076) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3342701) (lf 738671705299648532) (lf 3342701) (lf 3342701)))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 882795691481956388) (lf 10134560903)) (node (lf 1071953480082866318) (lf 7084306415907579953182) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750395977) (lf 9150539923744552026166) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121032761) (lf 138001863180344) (lf 8121032761) (lf 8121032761))) (node (node (lf 95667109314694) (lf 1008905283517022260) (lf 1062957271447273528) (lf 95667109314694)) (node (lf 1007679) (lf 138549069316126) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 9371900864724097204300) (lf 1810587) (lf 1810587)) (node (lf 3162383) (lf 7305586267904576503816) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 1144030864524427348) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 9297969755648862617644) (lf 175926223011896) (lf 175926223011896)) (node (lf 843811) (lf 1044920334828765192) (lf 843811) (lf 843811)) (node (lf 3178821) (lf 8560226075896518934540) (lf 3178821) (lf 3178821))) (node (node (lf 57728185999369) (lf 900815587817930768) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 116559910174766) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 85222217793558) (lf 15906726059) (lf 15906726059)) (node (lf 3539325) (lf 1044931880506163220) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 109962102112272) (lf 7674584207470803320854) (lf 1138823)) (node (lf 8633859947400709554314) (lf 963870381587218448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 9371765743541136310324) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413527748780) (lf 891802896575283236) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 110512261111941) (lf 918841537642201128) (lf 11811618854) (lf 110512261111941)) (node (lf 1482805) (lf 7895990176750040891422) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 7822338327135587500096) (lf 5704818709) (lf 5704818709)) (node (lf 16980484317) (lf 1062957274601717828) (lf 16980484317) (lf 16980484317))) (node (node (lf 1220629) (lf 1144014371850010678) (lf 8781695128555888640080) (lf 1220629)) (node (lf 4362575925) (lf 7527091329569755938856) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 9298167936022699835476) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 1044909887320424456) (lf 3490079) (lf 3490079))) (node (node (lf 15033958558) (lf 16643981379) (lf 15033958558) (lf 15033958558)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908965) (lf 936833944040112140) (lf 1908965) (lf 1908965)) (node (lf 3178841) (lf 78069083979790) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 138549404860432) (lf 140749300744214) (lf 2483134469)) (node (lf 103915728511117) (lf 963880277192015888) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 8265105214304626065460) (lf 114912724033677) (lf 114912724033677)) (node (lf 16711983317) (lf 108862053597222) (lf 16711983317) (lf 16711983317))) (node (node (lf 3020038157) (lf 954857689941966892) (lf 1044943972181000230) (lf 3020038157)) (node (lf 1499191) (lf 9150404802561591132190) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 9150593972437638709312) (lf 14430036119) (lf 14430036119)) (node (lf 141304224555201) (lf 1130531063778312272) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 30238650327059) (lf 1135012667535679552) (lf 30238650327059) (lf 30238650327059)) (node (lf 1135012671898681516) (lf 9150503887250951602216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6376054815) (lf 138553498501216) (lf 6376054815) (lf 6376054815)) (node (lf 3408175) (lf 6051198665889813790732) (lf 3408175) (lf 3408175))) (node (node (lf 99517413531813) (lf 954849988058529808) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 138550008840236) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1130511268139532302) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 7674737325460087685134) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 900806791725080606) (lf 882795691481808932) (lf 1105927)) (node (lf 61027123585063) (lf 1117010363385823248) (lf 61027123585063) (lf 61027123585063)) (node (lf 5033746447) (lf 105565330604086) (lf 5033746447) (lf 5033746447)) (node (lf 16711999671) (lf 138001998282822) (lf 16711999671) (lf 16711999671))) (node (node (lf 17043571204103) (lf 11678277678) (lf 936857585956028486) (lf 17043571204103)) (node (lf 35737953542185) (lf 116558836432926) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248956272712) (lf 9371900862525073948744) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3416479) (lf 6051162634893771505672) (lf 3416479) (lf 3416479))) (node (node (lf 118209782145171) (lf 13691805772) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 9372062974519473537064) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 85221278269448) (lf 17248821471) (lf 17248821471)) (node (lf 3391803) (lf 96766418944012) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 1144006672784883728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528713) (lf 7379562416274619760686) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899561) (lf 137998641856532) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424627) (lf 7674584206371291693076) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13355901063) (lf 1134996726899245086) (lf 140748494667812) (lf 13355901063)) (node (lf 97318524526761) (lf 92369580261406) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556937) (lf 117659958689846) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018089) (lf 114357464334392) (lf 17249018089) (lf 17249018089))) (node (node (lf 9346855575561) (lf 1116991674574110772) (lf 1062958370958917688) (lf 9346855575561)) (node (lf 1548467) (lf 6641602578033813061672) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 123158993305676) (lf 1826971) (lf 1826971)) (node (lf 3195157) (lf 738665109437841416) (lf 3195157) (lf 3195157))) (node (node (lf 156136825323532) (lf 1117010368419266646) (lf 156136825323532) (lf 156136825323532)) (node (lf 17248559293) (lf 8264961094718503436332) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 1130534357481406472) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 666610813934665742) (lf 3293509) (lf 3293509))) (node (node (lf 128104984289417) (lf 11677319184) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 117659421818926) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 85222217941014) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473791) (lf 1062930883168108564) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204363) (lf 112161125400592) (lf 82467130490902) (lf 1204363)) (node (lf 59926403915789) (lf 1135007169977434128) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 1044925283906158628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1006739467) (lf 11275624488) (lf 127555160834086) (lf 1006739467)) (node (lf 31339638464533) (lf 9297942726354516951070) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 9298077853035035983936) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884831944766) (lf 140754334285892) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 5704425477) (lf 954868679756480547) (lf 5704425477) (lf 5704425477)) (node (lf 4094074925) (lf 7379562412976084877352) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 139652204838996) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 8560172030501967134728) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 17046986878) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 8265096202707324796972) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1130533258238197772) (lf 15906676933) (lf 15906676933)) (node (lf 3342681) (lf 1044913185855160334) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 139646432993296) (lf 8560172038198548529174) (lf 4630814725)) (node (lf 130304812884133) (lf 1144024264971190288) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9150593965840568942644) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980418741) (lf 129752774836262) (lf 16980418741) (lf 16980418741))) (node (node (lf 81000834017446539126980612) (lf 13087637548) (lf 140751447654438) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 9150449838557864919070) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120885333) (lf 138551351017536) (lf 8120885333) (lf 8120885333)) (node (lf 9482770506747171569856) (lf 140751448268880) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10256777044238822162438) (lf 918844280247222307) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 9371900844932887904296) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 9372081019704308629600) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 8559955859918876213260) (lf 3391797) (lf 3391797))) (node (node (lf 125905424130181) (lf 1144001175226662928) (lf 125905424130181) (lf 125905424130181)) (node (lf 963880284776317062) (lf 9372080991117006307372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 1130531059349127182) (lf 16040911047) (lf 16040911047)) (node (lf 3309923) (lf 1153035863346249742) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 954849988058832926) (lf 140748494520356) (lf 4764803079)) (node (lf 97318524510351) (lf 16643981328) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322848423588385046542) (lf 9371846809433940754486) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114521783) (lf 138004279984232) (lf 17114521783) (lf 17114521783))) (node (node (lf 25840603750411) (lf 819754099167117364) (lf 1062963873080770640) (lf 25840603750411)) (node (lf 11511308765289750364200) (lf 8265105202209998159902) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 761931) (lf 136352864600136) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 8559919828922833928200) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 963886879429279828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 85221278416904) (lf 17248821457) (lf 17248821457)) (node (lf 3350935) (lf 936825693676175372) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 918828887084204048) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 105564793733166) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425576) (lf 1130531059751780372) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3187075) (lf 891794094777745428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338247) (lf 1144001175226966046) (lf 1153029267752779812) (lf 40133315338247)) (node (lf 97318457409704) (lf 6641602572536254922782) (lf 97318457409704) (lf 97318457409704)) (node (lf 15034097868) (lf 9298167919530025418806) (lf 15034097868) (lf 15034097868)) (node (lf 1040507) (lf 129752774836280) (lf 1040507) (lf 1040507))) (node (node (lf 1224988445433233416) (lf 900827140072210486) (lf 140751447654456) (lf 1224988445433233416)) (node (lf 1564851) (lf 9150359772062875484200) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 136353133035596) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 96766150361096) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 698139315498287116) (lf 1892515) (lf 1892515)) (node (lf 3260743) (lf 792716007318929422) (lf 3260743) (lf 3260743))) (node (node (lf 127554691563656) (lf 819754091852234768) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595131529) (lf 9150593962542034059310) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 1130517865746268182) (lf 139104127639757) (lf 139104127639757)) (node (lf 86865915133968) (lf 1153029266679037972) (lf 86865915133968) (lf 86865915133968)))))))
set_option maxRecDepth 524288 in
private def p35784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c942c7c701124a0e3d686e8a503170403883c2a4270664909527f833649e293ec19b03c6075493dd235011149e62d7806703ad49de1c383bca4eb066c08582bd03ae04fc939c72924e31f4437f526f80ea0f02936c67f0a5e0d3434f926ba26e0612934c3fb0b32177260fd269183e0c9c5b05269863a0c5c18c8b6e838b068402581c48c2f036c06e8a6a8c27185c2ba8612a4cf0bf417a86a90d49499623b851d08951fae33e8515017648042fb82230fd61cce3e98732a4c716b42e552618e4a03740ea525f8ce6424292ec5a70399496e05280c4a4b3168c323525786ae0b2292ac59f087e185a8a4c25d0cfe4522929c75f0f9106c60cc8037043e06c2928c0a50191493e34286830d7d47ee1a891faa49b03bc10680a50495492e1c2851b0a3a0eba924c7fb0ebb0bcc3b6875c8e931f743a452478b7a1a8c3325245848a093410680c6a4870294063524182de031a91fc0a501d948f60d1820d005148ee00d8584a4730dfc03583b4a46f0a3c18952358c561b8a919c2fb0a051c76043871d24631f84372522f8c561f023bdc77b0fbe1b8a8f6c01923d90f461f583d11ad148b6105826aa457011c1d652298b6e177a913c00b0e361f7c36352258332466c0da47db867a0d9a36cc6d90fb50e4e1be8392a4471f7c3bd522189de1404221521f833206c290ec2a90c8d1a3633e868ca43719f4191868ca43316dc2ee521786fa162c1ee8392a42b08a41895213853e163401d81b2a423162c1f085caa41f0b7c39287df0e95483610580ab01d5482e2088509084948260a585470319033e2a483610d49032e065800f019d481e2908399088548161a480e3030d1e6e19e879aa40718f42c25201864e17dc34851ff863a142c29591fd8aa20dac358c7b50f6e1da234cc6850d6216f4197851f0d3217ac8f451f98a8247e28fdc20b04f209c28fcc6850d6247de1aa86a4a3eb149434c51e98d061a642ce8584a3bf01441d446cb8dca1b2600586cb0d9140ae2f88418878b01dc1e250258aa21a847cdc7f10f5d3df62c681b0800f016c02e805f1f36408c7cd80fd00b601748128f9b00b6017402c901d1efa001c81582670c521a8c816400780ae3e6c02d805d23a6477c02d805d203e409c80e807b000e05a285ac6270bd6092a84dc2b302653e6e07e805d00be47a485a91e900ba017c02c8f9b2136062485c83790abe065a8f9c4990936140a8f8c54b032d47be1b18280a3db007c07651eb8a42111a8f4c057078b0e1c25b85c107891e6e18e836a8e9b01f43a646cf8d9e1e6c26a51e784320a023a7c7d10e9d477e81083ef23bd47961c281a100a600a28f1c4890a05478615482af0625477e2e091c88def1f8437b51dd8656065a8edc07d0f8547662d3805307551dde3d68776a3af12dc0af51d580f605a203fc79900fb1f8438e4009831203c2003c07d00fe016c02e866f0012001c211900d2052068402785a1046a0acc0e651d387ea47462dd91c88e47043c18940078b56162c00380010012172c05d87c903621b5636a8722815f05bc05751cf8f8a47363e8879aa39702b407643bf870e0efa8e4c3870781471e15485a50c9946fe0dc80288e1f46fc38751c58c3209c28e1c45f0fef1b6c38a46e18dc21c3a345c67d0d151e463fb8790a38317ac31151bf8fe61eba8dec127025a00a28ddc521093d1e36296850d08be1b843c651b9870e0f128dbc51d08ee110a3ecc32d06f51bb63ec86ec801316ac00451b599ee1aa468051b38fe61e3237cc7d10df11f363ec87cca36334dc3058baca35f147422151ada32613428d5c51f066646a63418698a34f1f843b851a5a2ca1ec236dc6db0f211cc63f387308dc31b848d1c7af0aa146863f287b08f2b1b643ca519f8c0a16128cec27b06f5466e3bb87ad0e4146662928448a32f0cb48b8519589aa464e3b887e10f311c163a087dd0e0d1b5e36b870502f1002600480010b160e4c2e591918ee21f843e1518f82d605bc076518d86461a3a8c5c5bd0c454626105826ca30f16e42ee5185841618240dd82448bcb15cc33245e38bc615cc2f251838ae615d4311518184860c4c0d38287054145fe89587eca2fb02c42fa9170a2f71fc43f151798fca45de190914ea2eb0c1c13a5173834606941895171841609228b7c4150a0545b603980eca29f19f48a7516b867645428b4c6db0de6040a8b3c76322cb1f9c38246f5a2ae0d9a36ec76902061b7437a5163836e0cc412151618ec61cfe3f3873e90370e241c58502902f206c40b8028a2bf0a3c8ad515d81b614ec8a1515b84160cc418951598a3205e28abc7e50ec5455607189b2a2a706dc1414bc9867a0cec5e4515185120b128a7c5190d1d45362d183aca2971c6c315c7df0e4918a6314857b0c5503c6078801701e51dae3fd83670dbf1b7c3b55149a2921a823fbc7d30fed45263fb87398fa61ce239ac7f30e69451e0de81fe8fcb1f9c3f2514580da03b28a1c33f22830dac89fc187227b1d8489dc7f30e1d44e60c391378ff21c5e3db87168fe31fcc3f8513586620912899c36b22631fc43f98760a25f0cf4896c31b06d602dc3b4817b22571b743855129816e05ec893c1030e0a1f9c3784b9ba24e2e6c05c89e4a24f02dc05e8a4486df14b42a8436d86de0b941b651258a1a0c6c0bc51238a620cfc0c251218826110288fc46519fd) (ReplayFast.packedGroup 6 0x41cc83386e9211712dc0b45067a1163be23a5d16706c91bee1bf86fa8dd31d2c0b086e89e9b00cc94292108dd33be482d805d001216bc97c90730cde3f5c92985c10dd11d4611d92548e973be483980090cde419c2e1901700b6416c0ff82bd24c24ac4392908d0fbe1b8c3a5808905c23d341b1823b05091ba637487ad0ea21bac3af87c90012172c9538587211a424433986930cd24a84323525f80a200242e592a70b0e423424e9299075e17fc92f8644a5f33be4839908b801219bc840805f25f2405c84580090b5a1bac3af87c90b994be677c908100be4be2980c19b04b207521cac37d07294bfe0cd81d6a4c3066c2d79260a5930ccc18952bd8b7a4b4295bc6a30cc54ad607b8086a5430adc95a529f8b3a4af2929c02f0111422e94f8088a04b02a42814e1d80ea46e270dc5eb0d46188a3f0c5ed0a0512ce92986ea878312cc96443bd870e01dc25b83c2875b019c93a40098fc2422c2dd8009078e0e1c1d6807107810eb6812801b001a3be484587e10b760e1c00483c71c3a386c1f1907b0b320eb41d58521077a12b42598503082616121dec7e1070e422c00483c7077940963f08009078e47448454f8f8a5e40923f0d081256e1f8477c806d1f1e422c97f85b725414bfe3f08ef9210200241e3908b079241ec833859925d707dc2f047e1a1020f5c00447cb8fc21f2a95bd08100120f1c84583d707923be483d804720ce4a5e0fb809a8ddf1f7c377508f803e03d23e8d275252d1d563f9875505e51bfe37f87d10dcd0026845800925d601c477c807700ae4adc84743bd8b760ef2847d05b20e6078c80b82bd25ae41ec01980890dd21eb4395908f21214b5e2dd92d6a5d70024975908aa5fb042c97ac497007a048a130c26106254bae84092f520b616d4839806f202e0af41bf805725d54b6625492d8a5f70adc09d52f5a5ea053c0a692b70b7219a297cc4a920b64b661bf92d8a5ef0ccc15a52f5a02e3be4839908106fe015c254905b25b3078c2da92d925df0af495d400980123be484592ef25e70e1c2dd83f907814bbe0048ef902ca4bba978c32d04851c06380875f0f3d4bbe80b908120b641cc15e85b500d20dfc975c4a9076a1dfc3e886ff027e042c94b52e1870a0eb296cc78107694b1e2ba8626a57f165c971529b860e09aa37dc4a9076903ce3ef86fa8013422c00480f320e515a6024813281e719d496c929b01e64b8480b92c70b7615a42b184b70cd20adc82d805d257d4b8694d80f3258e016c04486e90f5a1cac82d92d38ad2158c930c2bd03ad04261c2804d25a503ce9709081253615a42b1905b20e6042402f808924fa1ba4371824f0f5a1f7c395926103ae3e3c15e92eb01e54bb602e905aa5374adc94d52cf857a4b3a975c189202d1dc63b884970fc21e6426c52e98bce17e294dd2e125354b06085813ea57f49ec0eb52ab8afa15fc0144781a5561e0294dd05b20e64a6c84092c7257d4a6e839905b00ba4a6c37586e90ebe1eb43c1872b25814b9e3b887e10dca022296ac3870b2a01341f892d3887e0eaa963c3870b724b1a95fc05d01121b9437487e10f5a1dc4395875125aa4b4c02e819b0b72075c16f856d052e4afc83d92d78b324b5a963c033258d4b262568502a537017404481098006042494f9016821316d402e82bd095204fc94586ff0fa24a6a045c049018d0026845810925c24adc2b180090ad2416c02e808b0dd21eb439581d7056e4b2483984b7253a405a084d2e102114b961f885e08f771f843dd8570a5c716e42ef52e1a0b6078c83952df814a03ba96ec049014e089c06252db800604fa96cc1e320b502362f586108003022c000808ca5af0fc42ee52d18bd6189a962c5b70c4d4b062dc92b8a57b1a4c3224109a116002482d9073256e4af4968805d01161b943f087710dd21eb439592d50dc61f7c37d87510dd61d7c3cf82bd05be0a5c08452bd80ba022c37287e10ee21ba43d6872b25aa1d440cd85bb056e4b040eb82df202e15b414b8675258a4afc95e52d580ba19b4848908f25a70adc15e92d1a5924b3e25b9016a11f066c0eb81d30b66093c84786a30c514b368b28710a597084c18952c98b7619a2963d07b07e20f02918d2310ee14b161c3815107854b0e14b8132a5830adc02d808b0dca1bac37486e30fc21d7c3d687df0ee21e7c3a886fb05be0a5c33a810980b601ec084907b06fa4afa084c1350b760e1c1f883c3094205a426a813f00a212440848132a57f00cc1ca84910b2e192a95ec3f120f54aee0cd85b503ad4a760cd82bd03ae4a7439252b986fe066c2da81d7076a0adc2508668a53b1f7c371808a8013420482d805f06fe16d404586eb0ebe1e0c1da84a9202e066c37487ad0e5607540eb82b70942093c0048f8f08b6423c94e92a4a56f19dc84852b5852e0b7a930c19b24c14ace0f79072a51b4a3439652b18b5e0af4337927f245e4a9a957c6eb0ebe1f242e452ad846e089c18952ab8f5a1caa954c4f308814a9e2c485caa54b16f433552a3a4461f02950c45b211d4a7e01781611fad4a763519090a53705fc37380890116036c7a6923f1f1d48ae1c383f324554a662d18584a52f059c7eb5295892e0e52949d289027d45361c2914ca523016c09f800301114a3e0249242a51b1d7c3e485c69e9b00c40168f4ca5170dfc1da813d251349c43bf5287a4c6)) (q (ReplayFast.packedGroup 6 0x1a4c8444f4f80c6075c2c4845121093d2683a85af20de3f4c3d58fd70b821dbc336862b25fe0adc3344f458a3a11027a0c58b0cde075a79bc12902293cbe01c92868f93011c2cc83aa857716bc2da90828143499c15d816501423dec7c684a900d2059c7b98f891f0a0af42da92c125120ed2050c0a10012499c228800920ca165c3ef9086878719bc2e640a1a4ce0aec050816502ce0f0c7bd8f731f123e447c287c91f190f0e00483c308a241c21e1c3c308a2420c7ea905903ca19bc3f5929d20cd36a605480c6998f125c95842bb8012480415d49438b7219d4331493f852604522e7d27d20c10286050816500120aec2e78f2f1f163dec20f92671f1a12a466381671ee6125c5638cce8b9f002405082bb02ca173c97c816707860184004845120f23d2c7ea837d0072027c20f810b092e0e443b786c7127e250c563c521128b127c27c84428b9f002405082bb02ca499c1e1806102ce114483c90831e963f54838837d00724a1c2c5866f013e042c3b791a70d8e1f0c2b785c48acf03e45638f4a8787114480a42bba4f201c41e1902a814305942b38f2f240200240508f910b324be47c68f930fbe3e1a050cf7b1b52011c9338f8d06fe01a425485ad128a0ed43be877f24e247342e7854d0a9e059c7b98f89021600d4960866f027a1b2415d84d50142061c249871909c9173e26884912299159e2b392f900124bb4843456782ce499c90081650012114480a90831e9641c47ea8061013e19bc08580350ace41622e6c5cf0ac61732563cf411e9e3d1479b8f490f93079415e84a90f91159e0cd82bd24aa07940eb87270ace1b22557c49d229929c65388aaf05aa2b1a900c00924024a5c97c83cf1f194be603883c2a52f4a5c038808f2402166497c93038b6e178297cd08700114a5e94b9201078600241e79064a5df15240c652ed8b6e1664967c6750bb9421e2288453210d4a5e9008047252d480600492cf00e2480296cc415015d386670b8e190a054b4e938800aa59f00241df9200a5771b4439552b9883e0e4a95bc5950bc14ace363876ea0570f9c1ed907c886302a4218902aa5634a642c5803d0f86469c1ca529d8212421294cc58b0b914a563c0926ea51716542ee5287883e485a7c9c451089e3e4a940d26103a949f683481e520a549e61ed83cf20f1482e37c800aa4030f9c1e79082878716ec1e151f980d64ae28c6c0692515461602e927ca2d70f64943512983c64a727bec32522511fce03592d88fd7079495847e7864e1faa374c3850dd11f7e2db92ea8fbb019c96947d7870a4a623eac06b25dd1f4e0cc8f7c8f7f19f490046998d3247e23dec465241506d60cc81b4835f06640d741b3833206ca1c8c37d07210e5e1be83968f6f0b2c8b541d9833607620e9c19b03a50ed61bf83b483ab066c0ea469d8cfe1a7234fc67f0d3d1ed613b91848f5b19f48c6468f8cfa1a3a348c67d0d211a8633f86a08f570f8494a476d8ce64a7a38cc76d0e311c363b6870c8eb31edc3ac475f8f6e1ed2369c75f0da51d4e3af87528dd71d7c37546d18f5a1b423cec7ad0f391e263e987888de71f4c37947a98fba1ea23a0c7dd0e811d5e3f387568d9b1f9c36647878fce1e1a317c7f30c5d1e863f987a08e8b1fcc3a246c78fbe1b1a317c7d50c5d1ea63eb862e8ae31efc2b847a78f7a15c2272c7ab09c91e963d284e48f471e9c27247a18f4213923acc7a909c91d5e3d184e485e71d6417946cd8eae0bca005c6cd00151b1e363800a8da31b4400546d38da6002a939c5bf24ed49be03592baa4cf0e1c940525d870e49ba909c1a124b906c62c881b0a4131504933520582d64822815c389205547d634191f4a3ef14ec90251df83d6484a8ecc38523bd453e34291f6822b05b408a42178346085a352c6850d4910661c48418839b06840e641cb8342072a0e3c1a1038d07260d081c887530e141d443af870a0eba2f9c6870be50f0e1c383c2852b069414a448f8716123a0c6c16b031941ee194914e87570e141d543a7870a0e9a1dec5c10779033e34280cea0e70e148ec5067a0b241e482dc5af1fad0196032806b1f091ba621b83aa80131ba40b28008a02f05040144fd787c2419a7a6c6c3114318cc36041d78b5e066c7a681d6849b0aac1894247848e0be412647d187e647223adc4e505e61d6c3d447c980ce066c960927324f11cb61f088a080131ba480b905b00ce3f5c00485af20e61cb40f283c70fa20e1c95986e88e5b405c7eb83870dd20024839866f20b6066c2d781e5057a49e4396875f0f3e1f2490885cb20f6161c1f9922b09221354959c4a125014a8603891c8a52b00f445052858b7e472293ac5eb0c1904262cf8108a2bf0d5c8af470b8e160bcc3adc7b70eb549863af872ca4ab07949304fd78dd2059c7eb522f882a111a846c5bd256d420691785c89faf3f5c00490810b5a41cc82d81e524aa423292fc36305c549560b286e8a11b405c2549274a0cf00f4908919111413d3691785ca9df31b243be46e980123be495986e88e031c0409f46e99df200241f686e891430df42c592948e4b00cc04446e99df24bb484681610dd20024839866f20ce3be445085c1211a0e1c3928f4d0b5e416a7a6c0091e9a497c83d47258012405c3e087df0e4a498482d509182fe065a450d0730012170c82d81ff259e228432c888aa11b) (q (ReplayFast.packedGroup 6 0x1a829d0c545229d4e7e34990cca73b16840e452498cfe0a24924869ea38b03448e2473b84ba1c5c39d539b85120b3c15047bf8a2a1efa213c411084d15c63688570a73314d434f539786821a7a9cac1a70bea092a9c4c51f066a1504354835b23521a943009388a72713cc22353918b3e4b829c7c4f9088d4e363a48712a717168c1d553898b7a47a29c3c48b02294e160ef909ea70717d43485381836e4dfe3498244a6fb122425c422f845e4dee14a83128fef1fdc2305379869a44e434f53778b8249da9bac0b1034e090a9b9c61d0d411e46350879108c14dc61838244a6df0c04122536d8a221a3a8bdd17b0d1d4dae1a3869ea6d30a243aa417d824205f29b3c7890e114d962e092a0838f16940e35023817a2a22781c6db08bd3bbe37987149ddb408c777806b00d23bb2777d0231e06019c777502380b6017402f90228ef701741eb85b501121dec1da5195892e00f48ca8394a6c7166c9b0c04503914be61fc92f8a5cb1664972535f8b6a0752964c64b0c8a0a3c964535d849e0adc2509356a6b7043c14a53578312423e039908f02bd40462c680310dca1b8c03e862b0fa606cc808831f040e4d5a9acc72125064cfe99f8088a6af16bc02e901125fe0a241a186cd0e6f1cdc12e535580ea4a129a9c02f24a648c439653518312057a8f0c00f015647840e5534f8b5e19bc908534d8b1a00c42d780590dca1b8c03e862b0fa606cc80892ff05120c7c12882550eaa1cbc111534b805e0f8c94e53498ec20daa99ec5a726794d1e02785a50566072a9a2c5a700a60eba9a1c76306d14d062ba864aa56b00b402c92b4a67f001c000533d80a64b8299dc6e32673488c37d52af805a16ac07e92af010d4cde12c9010a66b16641fd9332955f01445575333809a1ba2998c7890f454cbe2cc9308a65b1b8c041532b8b2e4ca633c85dca64f01dc8e853258b260e4a988c5b3005a03dc98853238dd60222990c59325714c7e1fd85e0a63b104c2f9531b883e272a3a6c74d05bd4c661279184a62f0624039923ea62b0af458a53138b66017407d931184b2021c987d23503a94c361fa925ca61716ec2f0530987e20eaa983c03d053e06ca982c067057a4bfa97dc5a50395476e01f83cb0366476c93152f3866245c2976c14502294b4e2cd81c8a56300fc2c9929d053e1de436a81b2a53b125c1ca5297853e477c3a682e2a51312a41e783b4a50f164c90f919b072949f62d381caa4f3492434e5255808e0ff404d52018b4e07228c8c10b25a604fa8c6c2330391421e03892f28d9f1bec25486cf0efd4216085809f006a3be61bf8ef90df541e603883f90135419e02383ff0135405611980c4a02316bc0f381d4889701740f39252888b1114275844a9e9700f47a54a5794ae296c25d8a4ea01b0de40cb46fb80d21bea7eac4a920210bce39982f29f9f12a47e1c165201d3e3614782b49f17084c2c24f498c7618e41d74e11893a0eba050d1910b89019605080651f0d13562de866281433844050800900ca059426a83f920c9135622890530b9e135403183c720ca0fcc7a490689ef716dc3a8c5950bbd019683380650ea23e24336866f257e3e427a7c4a920191d463a8806520ce3d3a7b9c5b506fe018c0cd810b007a1b24069918c9e9f19b495f475180ca0284004845109ab024405190830cde41c206fc41d242d028e2e091b880cb02841e380a307f20ffc06f8f851f1a3e2c03285b502ca3dec25483b50efe47340b384d5092e3dca06fc0a101460fe400487511c22037a7a5c4970721384622880088a9b12a496044a58b2e089e2dc86750bbd037e05080a307f20ffc83c9067078e12940b2901502ce41c47ea82bd007a125c08580df09b2152c844867706f21b0c142828306be1a8c1138274894b028405183f907fe41e41e380091e96018c0cd816502ce40542528fd485770d6c18940a3814602841e3854d1f0a3e447c682bb00ca05947bd84a9076a1e0c93092551f111f768e6877e8a9b028c004854d0ea3114482c454d814600242a684512105159e2c485c48a9b028c0508403070a419c1e3800902ca059c228908720e240540f285a3057a3d3c3a885eb0ace16f440085848147028c82e80a107e6415c7c283c70a9a059c7e7454d8f561dc43b7854b01e6059482f900d06f2018408585c1032e19cc0bf92fb0cd1028e05083f301463e447c5854d1f111be62df91b88a9b16bc0f292111fae1f047b9862b02c63dec06ac06724a9028e05083f301aa3f0c00483c702ca028c0b3907520320af4031819b1fb2042c01e849701be13642a6847307221f743b780d301e604ea06fc37d00c6066c3cc8797234e1b24079862b072a04ec2b180df03b1153684a867314bd129601e809f083e1f72051c00901420f1c06a83f31f860594031819b03ca059c8088e1106fa3f4c085803d0f56125c3b787750d8e1be48e680a3013e4bf426c84d5064214340bd854d094a404e3d087028ee31dc43d54fc3a0fa079483747dd86fa042c24b86c70ede0e4206ac0a100c6066c1f99067078e05947e18f4920ea41f480c837d057a059c7ec810b007a125c80981d30fba03549598394a0271c9c39486c924e2034c09d4fc380c6274c7a4867321293d262e687c10c56059c2d78f4924aa404c7eb8fc2a0cf0264050502b8a36127a7c9c67321191d467a784510ea2) (ReplayFast.packedGroup 6 0x3e46b54d499a9203ec6cb4d4d9a9a35f407e8dbaa7e305ac0cb51299c7e380c7548e7f1d7216d41e99128a417482c09147f387ae1fca9f7c4a90ef54fb62da83ac9d4b023418684f7060613f46c38ea51b5a03dc6ad806f00e237cc1358e55097212a45584a9781ba2a5a558ce2b1be60c0c184816b1c960b2415e8ab101b22f32752c06d00ea01cc6ad8e551c5637cc1eb87f31c953a4e74983e11d493a4e74583d51d253a961e48ea48edf167c02383fd0edd4fae06d8d7ca58b17ac96253e982da05bc1c28047005128ce51980bd13b9270604b89cb017a27029f3c1a1008a00a29f2c56106f6065a9f1c15102d14f7e8a581d4a7bb0f5c1f18e8aa7b700c40168d8284e7013c139533f8b7a386a5b2c02d267d2d6602f83b4811b361c0468e5d1c962d646ad802d03de0fb499f92830f8e2d92908c5ad24212d963378b651ca24d3c7154b6582da05bc8f28e0b0b1a172c2d78e2a96b3023472e8e4b0cde361c57e830d05f62d949ed81a10486382c71581fb006e16340f585af1122172c44187c30f8202f48d38b59072639541f98e50a7b7023472e8e4b15fa2d949ed866f02da05bc0148385070e394472a858b02ce05946e88df3095246529edc047008a010c7288e0b1ba207ac9584b6587c22d941e383e107ce4c7e7288e59261b167c3b74b65808e39423b7c4350755023657e850102da13bc0b7808d0ede00a41c28b65088616042ca8e690d2618325b2cd8702de05b4046876f005203d457e859516c94aae02f81e901112d961c38e55070a39441e48039259e10046ad867500be177c0ed8e4b1c562004371862b244647e2400c1e301111dbe6c381a11c1600dc17d830d0486160c04680f515fa165440081db16ca0f1c308841b0ede396491093db07fe39546ad805f16b203f437180868edf0f1c0d08e0b07f60fd47288e550b262d643b7839296cb16549674801811a03d457e859510020f1c2f048019002356c6c381a11c1638ac17d830d04862d940ee8e4a96cb14042778883112202f41ff8401088622525acce2b00d616d40d08e0b02da05ac31592230df60ed46f984a102be0adc72581dd24dd20066c381a11c1638ac17d830d0486077c44180b7100103d60b6816f2555023657e8015002602340ed80f50b2a2d942f083f51caa463c5ac8dad08b639925b2c30d060616dc2dd8e6504da39549ef935881eb02340ed8afd01ea16542ef86771cd103d62dd80f516ca395207ac30d060605bc0b585b704da03d2046c08d0b6e2bf42ca8013002a2d662f58584811b0234728802b1b0e2d646ad83e3261a396420f93dd1ba24c7c7a553dd87c600ac0278e0b26424c7e3bc86eb267d4c360468e5116b2356c1f1802b15fa361c18682fb261a013c1218e0b0b264cfc37291a70726106c30986931cd14c3657e808d1ca22d646ad83e31cca00ac2ca8d87061a0c0c27784fd1ba2015424f8497267e1b948d3934b1e96158c20d93dd0372392c715826d0c22461498f857b04b239549868daca7bb02e44e6535988b636b25acc08d1ca2361c18682fb09de13f402280430486374424f84971cca0c341818e2b04da4f7c6d6825916b202dc4f9531f80d605bc0b583cd26224f72046cafd061a0bec029824301192d9672c84511b59023604685b916c902362ca839d07f60fc472c8e55089e02347324b65a65639a257ed31f1cc2361c57e8e51008e356c9ac83c707ae0fb45b25359808e356c0298e0b00564f8c9ac81b0a7c707a47254afd9b0e398498f802b0b1e2bf410f8e0b008a013c6ad8dd107c64d2c3bc86eb016e021402e8e2a96cb4f9472e4afd89de14041c684491b0e3984211931f05f60c341248afd009e37441c684ef09fa4f8a57ec4ef0a020e342248d871cc2108c98f802b05f60c341248b651ab6382c211858f1c9607a40d88afd0e42080c3bb8393078e0f349f2d1d11ca92d9670580431ba22d9414f8e4a96cb0bec1848b6480030f1c0004b65856a2d929f1c49f092e2e4a9efc16f02d603d29eec0f51b594c7e17d830d049214040b684ef02de05ac7308d8727c6382c10f93df088e11241c280290afe211c715931f03b64f740d88e550e3616d4035862b03aa093c07a80e31b594c7e715857f0af2220c0f0931f1cb94f7e705821f02da05bc9ef8421084639647288385005215e471583ab07fa0fec6ad81fd03be220a9f1cd871cc20bec18682490a0205b4277816f0342479401484491ca2108c45a80b710454f8619f8368a7bf05b40b788b3116a00a26c8d3df084210746c853df9b2e108c74753dda3924f6e1f983f103f94f6605e817aa7af04bc0b453d5898e132451d53d3949a4f462648a5e8ecb0e2c1c384b88e930da43a48764a79f1a1c0adc5f10a0505560aa815b00514f36297867f0a1a1d5a9e5c489093d09ce1598272a7930e141c48440a78f18fc2c253c1840e03749e053c58ae6192a9e1c40d080a16ec8dc53c1869645229dfc50d276d4ef6236852d277714349db93b9a34a15429dbc325016e05ea9dac35306c21b0a9d9c48108894ec68848f29079a443a9d7c3df07ba3cb2611d10b1e420fac88642738b4a0732137c273060209ba606d3af18460b4c60653af85b20b2c62d53ad8a821ab49d5c35f0d490d9e1b393a9a2621a7a8a4c61d22911f9e10387e6a74f123408a53a5865e46a29d1c34d0a7a)))) (q (q (ReplayFast.packedGroup 6 0x1bc6e08e3f1d52380c8e98167033616d46ce90851bc106660f78e7e8237398408d803709ee13f40cc8d7300da01c40378dc11c7e3aa470184b90b6a12a437d8a370efa3dcc377c1671bc1066671f8033023600dc02b8e7f0332078c4008e030dc64a0c03b862b24461f1c754934f1d8616e433a91f8833304d408d8199006e015c18183091cfe0b240f182bd162a3d040f98ec28333046c01b8e2303be164c0198057001a05b404486e5234e01f41ca929d036612449618de08237046c1f18d72823700dc03883c91d5100de3778ec3006e3a5c1f0872d1b3a1bbc76180371d2e046c8c78dc1013e162c01c837d09de1404224830d05f606646b980f714662054125804f03823784501812102320e5402c92b28333046c01b8e9709de140439684491b3a0c3417d84fd0086011424f8de10496125c66280bd1719046e8c780371d2e1cb46ce86ef1d860c340b682fb02de37040cc83cb07ca3aa46b98387250a00a44e0824b0235066601b8e970e5a2bf46ce816d02de205c07b8d730136076c0f881671cfe388c9588de0806f1cb46ce86ef1d860c340b682fb02de0e148f2824b006e00a48c7811b250a3aa41ea8817016e22c208dcdc11c7e0c341818ecf04ea096440480b7115100de3968d9d02de05b48f28e230dde3b0c02380511ae637840f69015074a463c6e083ed00b203dc04f803703324ad440c8a350dca046c3645015808e35cc186872d05f605bc0b691e5049636743778ec3231e370407b83ed14651cb63778ec307be3ae48e98e9723ae00ac020804b009235cc7118de103da1cb41ef8eb923a63a5c3bc86d5202a39fa8ebc6ef1d860f7c75c91d71d524a1476785ab070e474c74b858b02da05bc07a80c50052497410c8e3f03423704711806304b200fc0f092aea3af1bbc76183df1d72474c74b858b02de39848eb923508364ae406282190466388c01f93250ef21b5490f81db03da1c746b952b9a3ae0f7c75c91d31d2e162c015804100960e4c6b98e230ef2017c0f69322a46b475c1ef8eb923a63a5c0b780c70082012c0248d731c46378402f81ed26a5474e02691d2a3af0f7c75c83d9079635cc74b804123a710dc9205067861a0bec0b780c70196012c1225011a31e3702377c3df1d72474c8088ea91ae6419c37793351d2e0f34019847d083639841ef8eb9266a3a5c0ed81f31c4639fc992919b20291bbe83381db07be3ae48088d7323a63aa402f816b1b3a38fc2da918f1b821bbc894c0f722aa4c3a833c3df1d72474c754918f1b82116c76785b70b2e178280ac59302de487c98382191bc2012406246ef87ae35cc377906707923a5a808c50109de1bbc38e9067089211f238ec04101351bbe18682fb02de07d40fb808d048a010406243dfa25237048eb83df0dde3674026871d07e601c407a91c88e3b1bbc1ef91291b8240447118d471ae600c407d8059202a1c7471f9309010e4d34761867525ad4056754912908a2370238ed011246a388a1efc46309de14042208e97225237048088e230dde367480a9241043201046b980fb07be016438e923583d239fa38ec593007e1c7490f5129a022388c3778d9d08c61404277816f02d6398480a8219246a01d489480eb1d2e11041278267007e164c9208ecf1c7e01042d98d7303be0174957d3df243d48d6730816b246a49fe13380f0a46b3aa42278ecea2531bbc6ce804d070a118c73090152022388c0b6816f02d601d4075802901ea09dc71f92e51d86078444f50158a0213bc0b780cb018a013422050118dde3674025816f202a398240fc1f31cc11bbe9908e3f246a35cc3779011246a35cc07e881f1b82118c28084ef0162111c0b6816f24fe3b0c8948afd23ca07cc98d8e96a253017403a8073225149fe91a8d7301fa00b402e80870dca469c808881f1b82118c28084ef0162111c0b6816f0b863cbc74b91e520e601d42055011a46a35cc01680fd103e351c711927f1d860fac0f6858d1c7e01749579011010d49fe71f8e2324fe3a5c990830d01620bec12592351ae6077c95c5321a46a4c261f48d72a57348d46b9805d005a03f440f8dc108c6140427780b1088e021c371862b244628cc0b583f11d5216d49379289076a075415b8e030942093c847527fa46a35cc01680fd07be4c843bc86eb1c7e01740ef8086a46b207c6e08b1782de05ac8a249c182da05bc9f3481f88c6140427780b1088e05b40b7809f01f22c5c6b98e3f08a611447678ea9070e16fc038923523923a5c1fc8039083e3b0c79787730dda02fc10c89c1103e00a24e0c04527ee270291ac071008e4fa41f985790755475e2288ea8962f38fc37783e9256a48d404f80591c7e114c76791d71c06066c01684630a0213bc058844706060c2495a86e5234e11447548e610b7e4ae497f927f0ada3b0c364810b1bc20b249848e2303e64b9458b841f1d2d4c26231850109de02c422393211d2e165c0289308a5730af473f51d79c7e00b402c93f907d24ad437286e3234e114475492b90c564bfc15b91d6a573158c2d78ec3077a0fc495c8e96a3af05b40b584511d5201dc8eb530fa61e4ad29fcce3f0ddf078c73f4137878e0212072c19b0dde18ac0ea81d301ca15b409b86c6a7ef078471153f58a7a061a9f9ce3f03ce3b0a756c58903ce17226cbc5190d15353622984511d5935266a68d4901ee) (ReplayFast.packedGroup 6 0x1cac941808715fb39741f28e50958716cc0ea82591b59285e181808d00ea0c341358057120a00dc5198ab1142e39947288e2b1b5a39746c383e52621285e1f78a16956317ac2df862694670c0c0468075061a09ac48280371c5636b472e8d871cb200b41f593131cca17ac2df86250d4639a250bc43520e524266ad8e2b03c6392a2b4c04b0ad1241601b89091209257e029804e921316540ed8226920b00dc12a8815902a35bc6ab81e51abd22c64848d531aae07746af475b82de1d6a40fc905103e35ba40ac8151161242648481e903c6381a484ce2f03be383a482c9051c76077c70f490583ce07b470348b19cf6079c717481f9aae07846a9481583de078c71d475b847603122b4c5a10482072212ac16502ce15a43ad81db102a257c1ff83f909ee13f425c81db06060c2416488b1103e0af40ee82550952024448242558a0213dc27784fd1caa095470c490582da05bc48289090051207e27e84ef093e05b40b78dcd1c6e207c719495f83b61d6c40a8595013601b4038895f1b5638dc71587df08b6390a4afc8b109ee13f425c830906060b240ed830d057a07744af826b1caa36b42548ab1142d257e2ca82550fbe385c6d3845b1c4922c60ed8def03ba37cc12a8dea902b22c440a8e2e916337546fb816d09ee13bc27e816f07fe0fe424f8e6d097239c440fc497095225844af8091005120566fb80670336375427b84fd013601b40388db1097239c425485b5102a1dbc0848e751b1a0f3c84248159baa13bc27e849f1cda125c1e48cce8eb7076c04a85b9256d1bbe3778e7a8e5b0184960456983b615a473d8e5d04aa1bbe70f81dd1c7515a62b48e2b03ca392a374c403013515a60ed82550947128c0f581e11c5d128e70781e51c0d115e21d924087bf188c13a4255808a013a0d9c595261505c60b6816f0b02160c01440839cb235346d640818b7a189a027c235273900de1ef8eb9006e013c71181711ae61004761808103d639fa040c03707be3ae40b88d7307ee3aa42008ec301063a5c0278e230b260f1c0d991a70f86020493141b3806e0f7c75c81711ae60fdc75484011d86020c74b804f1c46164c01f83c702da0e5494e84911bc2010c09982971cfe19bc8ed417182e23aa40418e97009e388c01f8037078e13dc27e81b31c0612e412a92ab1cfd095601b807b02e2020c2048ea91d2e013c7118593007e0f1c17d84ef0dca1b8c8d39223072a1bec24885b10b2e19d44a18ecf0c8a1a8c8d441b3a7f205c4754805f01063a5c0278e230b2600fc01b83c702c2378494e923124a505c60418e97009e388c01f8037078e0f7c75c83f51d8607b40b8808904aa37840278e2307be3ae401b83f51d8607b40418e970b2600fc1e3816d0dca469c03e8395072606cc3e98491052e15a405e8d9c84ab013c71183df1d7200dc1fa8ec303da020c74b83c726a605c602b80592021013e0418e97006e0f1c1ef8eb902e201140278d731bc2095475483f51d861eac3bc86eb089638fa12ac171001a012c57e8037008a0ec4041840903e609520b8c1711d86207c0b88ec304ab19d40ccc59b25c505c601b83df1d7205c46b983f71d5216b40418e971cfe19bc0cc8de11fae079471f419981324d1a0b8c0831d2e162c2e181a1006e0f1c0b6816f006605c4754838700524fcc02b93531bc2022437291a7072a124484d4171810601ec2e1803702370ec4204408387be3ae445883df1d7200dc1fe8d7307f63b0c0cc83df1d7200dc1fe8d73023637840418e2302de05b48f2802d07de3aa402f837f07f63b0c2d683c71a8e022437286e30c56488c5ac86fb0a66128c70180731b8238fc04f8457033649bc0ea86c905160954128817302e21d6a08dc0831c46014c0b680e5893a426a041c3df1d7200dc1fe8d73005a0f7c75c803707fa35cc1fd8ec303da16341f78ea922d602063378e7e806f00dc39680811b8201d4036808281031cb401b80811c0601bc03b80839ae60f5c754408182363a5c01b800d07be3ae404180811ae600c40168e231b3a169c3744081810628cc396811b1d2e0f7c75c808123a635cc6ce80350ddd020e396811b1d2e00dc1ef8eb9102a020c8e98d9d1d4a03dc6b9807103ee3aa41ea8ec28107205401b808f07be3ae408d8e9723a6367404f881503b604d40688e3f0e5a00dc02b8d7300f2020c37180e5049e096476785bf0c5249dc1f6865124d23b0a041c03700ae020a519c03700e23aa409a8e3f09ee0c0c18484fd097239fc16484a9057a285a40ac037102a35cc0388ea906fe38fc0cd811b1d2e015c1ef8eb923a6367404f81671cfe378425482bd2321205608d8e9707be3ae440a80f71163474c6ce4815826a00dc068807b00f2046c74b881527e6205e2dd92e4902b00dc71f811b1d2e015c1ef8eb923a6367404f881501ca4cb240ac16b01c626aa396c8151ae61cb408d8e97006e0f7c75c8e3f102e370403a807323a63aa47018d9d005a4fba40bce3f102a35cc396816b02363a5c01b805707be3ae440b8e0300ee3aa42da91d32252367240bce3f102a35cc396811b1d2e00dc02b83df1d7205ac8e98d9d005a03dc95a809f0dc6455407248158e5a05ac01b805709ee13f4036807100de370471f8ea91c0612e42da84a90df62b0c51b878301b24a02396c11b1d2e00dc02b83df1d724fe46b9806d00e2)) (q (ReplayFast.packedGroup 6 0xb4c58c53ffa2ce0daa94ec5212539450606d853b22814d2689d9348a7fb1d8c1b653fb8e32121470153f986620c1c1538242a7ef4c149f9d3df06d54f9e5fe93e58f364f7e71d8762a7b7148440d52c78ae64b1a9ecc28317fa31ec5a381cf05a2425a7c5c30705f20c347c553c181ce00a29cec12500514de6205843508114db630f862126594d8e7118196a6bf388c573532d93024cb29acc69123b7476c3f75353852200a29a7c549028e06329a6c985266d4cd62a49334a66f0cc48b98584a66b05840c6532d930a161239dd1f706921cea992d129068a1c0c991d13b030d145619385150bee1a443f6912b1ca14c8632e8584842f104c20a8216a63f084413a531b86be1a1432e8f8ba2e63e2c189531181b62aca987c04b25a54c1619e9304a61b0cec905530b80ea1022984c7650b094c1e8b3836ca60b0cec5e752ef81b2061a972c139030133a66d88ce8a5ab2ffc06c8ae8a58715cc33452bd960e47dc53a52b9862645cc1078584a56f037406d8a98a56b2ffc8fb8ae8a56701341d752b188fe438a957c06d1b394aae206840300e246e294ec39908814a260558216a50f44a45d6528181b614ec0c352698102033a931c6210b0948ee29b91f8a46b09dc919c0990401109e2338426a463083c98e521786761bd2909c537030d482e1b492018ec645946d851f981b6450a8f0c61f2639476e36f836aa31b012c8c651d78272466e29b8184a32313e4220515586760dac3b19165225314649db509b860e092a842c2a704954206123824b04160a0a80ac6570b0940460db82029f1f05bc8f04f7380a603127a0c67f1f1d39662928e5896b30f2c5ac46fb8b6a1bea756c5af1d59200602e88009ddf0f5c955477187c21dc23c0c3e10f01159e2d585669d9f14e49e04ec38a7a4de275cc1e5269d112e1f6844a9d5301a49444ea180ba4cda74bc03f250d1a0601e929c8c5f1a0431747a98d021ea2749c3251ca139fe1a393989ba30ca46e84e71807e4c92734c06b26bd1eb628887ac9ae716846b942ab85564d6a028c5a300a1399602992009cc307d49b147c987fe1f2272ec053242539663418435085248cc8d44e558fe238fe29e8e3e9ca3145c9ec4e438a2e0da48b393d8821341cc08482429c7f0d3434f4e3b8fca41ea71bc31906c938ce28993b69c4b14f43f8869e9b63145c6d84e23851e37ca70fc6c5019d386e168836c9c33061c77781049c2f027c01a920a9c233e6c34f4e0f86ae09aa701c4110a1e13926fbc6b10aa137ce0a48359059137be18382f7036e09126f0c31d26d9374628c817a9b83182c8fa4db1817205ea6d6c64f0b0936ae9278ec09b3b0d849774d87808a07c40274d73809609040e6443d885e10f42814b598066162c2d6808922d61b9437191a724460e5425f8b58830714ec8e181829abf00c42c6916a80a301447084d5b857a3e523c0c1e51e811bee37d87812609333e0b6816f199d355e2df86229a9b13dc181876d0d492b0e2a586c0956342040ea4a378ca24dda3adc2bd03ad020e02c803700921d6a02cc0590106356a22bc4571d420f6c745445787920f3c74740839abe00dc04183c708ae02349208d57087e2ac222bc091010700dc27b84fd01060234752807100de12e422b8e5d1caa37cc56184a9146d2b0e749876f07ce396222bc083011a00dc56180711a99020e6af803708ae04246b980f500e201b46c38e930b6e020a6c3cd87006d35ce01b8d5f0212355c6b98d9d03f6026a519c593146536766af80371aae01c47498ab09ae700dc6af8457248205bc06286090bba19dc6b94d879aae2ac26b9c2fb09ee0c0c277816b27c9357e00680410119355e0b78241018928ce01f8a329563382c728803f1561354e01f8593243d353672a8e6500da4d62443c16d02de221444380289a8f007491d4ac3803600742ca85eb0b6e1612558c905006e05bc06380c5083608641208e0b0b2628ce1c9919b243d01665588e59006e28cc72a8059089e39942db8e1b1cd12ac601b8d4d146639545588059120a2b0c72884570066395402f8ea5010e1b8c33a862b244616e48fc8e2a95870fec9864ab1878e0f341e9931e9467353401b8a3307d20f8c72c8d471ca128ce55880751b5a0c0c186826b1c56017402c85bb120a00dc5198d872622354a519cab106060c3403a826b1c56017402c85bb006e241451980890dc618ac5618d53a5a23992558c3871a9a38ac02e8059120a00dc0b6816f011a00a451992d503423944705859307c6022437291a700fa4c9490f841b15613536006808d009a39441f1800d011a01246e8804b1c16013472889052562392a57ec60d0186183a50bc593260d016601b8a1700b20f1c0848afc80b3016472e4ccf8342012c0144059942e333c006804d009224147288dd11a9a36b402c93529a9b05ac91f4ccf942e354c6ab803702de0314667919b1a99355e9208a169aa7285c51980369a9b106c21d843f1cb2485c7284ccf920a00dc10c82410fa6382a519c16f14652ac610c80cc946700ac01980311ca2382c21f82410199285e7158a33142e2ac40468073120a39549f78df29467285c5198e54956300b46c34a339b5a0c0c186826b006e116c95e8e64942f28cc0468a17060601d4186826b001a241401b8ab11a8e333c7154d4787de4c32667ce6527b6023402b8ea51586) (q (ReplayFast.packedGroup 6 0x467e1af9380a2ab458c18382b496970dac3b089518fe24dca3edcefd03c23cb238dcb4b18fd17ee18e868e835f17ec18d81af068245541b5871b0ec517ee8cf81af22aa0ccc34d86c31b8217ec097811706360d041b587db0ec645942898ce88fb70d0498645fd9eb603dc7d345fba6c61f6a2b2c5fd0aca17ea3edc7db0416455419981af068246c40db8277048a1a4c30590d106362544a3151b1a2aa0ccc0d7869b28021b0c8d847dba2aa06bc34d94370d860d041998dc10fb65084a2547db98fa2f3c631831b1b6225448b387daa8970d04a2582d30636518e1b5916728c9512e1b687610ec61fc48b29462a8430ccc0db82b5050e02c484d860b284202e46315421a8420b4ca25542186da1d8c8b294210636503aa10c36d0ec20d0418d87450fe219fc3aa94210d3951b618d920aa8c70d0418d944fa8c605eaa25c0b919f150de0d7940106da4f663b087f106824f6284dc33121360ad2a11c7610fe24f6629c869ea703188430f9336a61b4ffc0bc41af835e467e31a9155a2aa34da8a9d1530495405e27c84b89a3303c47d14baf85ce096a5cfd3ff1c6506be9b181ae972f0c6c19e898da7fe36c24c4cbfd1a4e2b9c67b9415129b4b346d845e78a6e450a15fd423160d0a3640d91e8835f25340d7428ba59a4a020d7d15528da06bc4c48d370c820a2c6408bb31a320cec18d828c85170a2c1af8197019e1884a25826721a10a361b291671c650a2e4a6836d0ec645943b086c506661b0c1af93f122e60c6c4c68b9f172e4c34726819705160a343208313056a4f641028211037a0cec80b82bf0ea90a362a4881b06660d7c8b98307269e0a342b8c5ff233d0a36148830723c20aa45d7428b8a92206c726836d0ec6459418d8b9f0ec20ccc1af91732702190418982b527b20814109863f1cca072419d93c7273e4314015804b008a1d542d4862106fa163c7ab8f0b033e0a2c14690cf0166001c2f38570a7030d7c183934f04da187c9e3534f86be1884136530d8d8a0db43b19165172e1b0c9868284972f45943208b96a61b1a4c9864b9f822e04bc5cf530d931a0c6c199835f27e245cc320930d0626084412f934f056a045c5cfc17902ea144c05b8b9ea69f4fc40de8197202f15249a78d9d1036405a986d3f1060e0a4415491e1032e2ebe199835f22e6152440d93c70c4209d42dc93c1012607fa38dd1650e3526264a6833122aa51b40d78989175e46c66e08e87863631ec9868cf6975f4554a3681af131234fc63f8d3b05a6065ca2790d093131b141058331175e26249c0940093130c6c361835f0d8a082c8aa836d1c961d8c8ad91651b6226225d7c31b0d860d7c362820b22aa09dca00836d0ec645946d893f122b62626198821919ee46c432082a928e506be0d79155050226249828e8706364ffc32090d127b20b4c5d78e331a294f665bb8e3318d542d65d68e331a253a1e63f943b1a7526362928523172d2626982831b06d61d8c8b286c50e372eb471986411a2506be8aa8331035e34fc6408d3d0d863704169831b19fa48041b641af832e50dc0db81db27b20cc48aa80cf0b7a1c6c3208dc1129a06ba4a8c2d327fe50424a6cc7b05a634d20d7c31b260a0d943b0876322ca36c4a07941119d225344a8851302f606bc855471b82d6033c2de854906364c1463f8989131a34ec60082d30fb61d843b190ab22ca06bc0bd85050a26345c040866909124f3a0d7c1d120ee3a1c1988219052e02c405980b5035e1c6c363828b0eaa081485a5437a86e4f66982831b06d61d8c8b286c527b206dca38831b06d61d8c8b28db122aa46d2a38c3310c161904a389473a8e6092aa38c307056a045ca388178a8e702c40bd94718a26344a15fc189212e0afc817546f8602092aa36c6850d0634faa35cdf3032d51a61698e438636390a5cbc31b19d236c47198b96a8cf0c6c6d84b4b9696073c60053738a724dcaa32cdb119f1518e26d869ea6bf0cfc9405155a2aa4d7c9a6c31d22b945569a6831d175a455463d54618ec2517e89d9280a8bb49ac71f545b89d213e4224545986ba4812a16c12f052250b2a2bc1651b3951560b28d9d032d514e0d29352a69b511c9a65441868251028e2d3a3238a4fd29a6d34d1a71514621190eca89302c49f3c69122fe37429a6d34d26c60cec63d534da7ce1a14a24831d06d61d8c9f3934d286b1f948b285191ba21a4405885f525e54d369a68196a727139c9c9534d8d124f9c1af868502d6513c31c94350c42187c9a6544f8a920d7c36293ab289b1884133944ba40a19a2a24d3f122bd511e18e944586824fcaa21c687041e0c4a977c53d25dd510671287e2a87f051c80b543d80da026aa1dc2d321a150e618e93f2a86f0a0ca0090d0a86b1a24a0c543386620c4c15a81c1247945a68b48714a863138c255542fa2522ddaa16c141270d50ae23583b308bd50a61b29427a27a0612a12c1b703f5508e53a94151681508617882530585507e1a48186a83b05b4148915aa8371464194941302f1506606786730d894f0607493c0a82f42fc82582bd21fd4c9606d853b2649505606c83492425504e8bf907aa803504ca008b48a8270b741688c7ca82336c4631540f9b622f9aa06c1c12485502e867909704a61d52a04c3992795501e2338102a80b38ec388540381de3672988cab30a762acc9888186a803) (ReplayFast.packedGroup 6 0xd54103864106560364a38872f0e060c9405b948b044617d48fa5471869244ec39a818704ba14a4a38549397fa19040c08aeb15ce34e4977948d8e22459485a548b864a38cc674532383022eb2543c18f17fa2a1ca438d36950f06045d88181150e0d2406c93228d971b2c0445323a0f64c8c3f15487a82644a2a3dc1eb213d2bae1a4834b15d53c1e94483129e0302dc5d84ef39e023bcc0f58f06a8bb139c24f544b89f613b424f53238a764c8a773c0fd1dcd3cc605b8f30a893152440d538588ce4e12a19c20b04ee09129c2c0dd020548369069069270a3c3a906d20d03ce07b482947918a721e42a10c3451c314fee036826a829b053492b528f860e0aa4122526b8d06033c2a485bd051937be97787170ff24dca0c0c18114e91ce6947826a8303060439c833104fa4fec1bd8693036e0cc46f7926aa7f706dc13e833105fe49aa9b7d36f06f54af678990a103be41b2906cef503c23bfa7cbc57d0b02188a39cc1810e7209e4198835106f6063c3558ae7226e34e25d7c3310382483239cc18f0e722d1a4c4d13b25791ce6573873903021aac1988dc1175e2ff43208c7b0cbe344c67b89891a4e0ba4a0a853727f52ebe573942117fa03640e78f971a691ce6a198379168e2b9c0c08baf28660dc45fe86351a7203641a492ef0e221c548b286f30e7231ec14781810662370432086831a2633dc05c8db10a1e05dc07f82e7022e096c15a81e3038608941198d8d25912ebe573943306f22d1c69c8181066237041a28bfd01b24bbc0e787110e2a459439c8cf7175e36c2a1ac5b90b0950ce5739433066250d41b98c7b1a7214f41a68f11286f04d4a2e543586f60d3c63d5433968e5084a1992b71d8550ce601948d1a79508631a8180a7cf02e40bb52af865236c28aac2b51f1f504c08b81af865245620c0c1af196a3e3c0c082ff22aa0cc40db926ba86e07e28b1c6790d7545560c0834f168e31ec7c7837321a242840f182bd1e26059481b4f8f86e2060258cc34d0a7a49ac9d14a75835e32d20c0c1af030232d215fc3cb1e4506060c0827906620dec15f8331030209e41bd818f1f1e06048c4820b04d6455469b86bb0d0a187c310820b04d601cc788806d003a462453a8b192452205499b4b19801a005c19881c3048a090c30480c694eb29d458c834506524a04a1a8710a2ab1aec10583310d0a03b48c7923f0046090c0e1919ea26f0d3489b4f8f866209e4339837a9e230a3c1644ee580de4aba4c9c0b128f521ae194851927cd17f62fe8f12830306bc0c0886b26c63152435c9931dca06dc0fc81b71a6e0cc40b3886b05693b960d7818116422f740e78993214206bc59081cf212e0b543398cb69c973b9479880fd1f4938ae6ae8d5b9c9e07bc72f4b079dca3b6c07c8f0c83030cc44c9837b03020afe0db81f9057e07ea435c51906520c1c6f791630bea512215fd155036e0cc4047809902ce0ad40d28307052237bc33c859722c617742be857b2841060669b8181051e0b2415f818f15322354469828f066205340b08143056a38ec0e087f5005238fc0b78c030d0a50ca15fc181132634dc0c7828f05920594198837b029a05840a88143056a3e4c15f886b1c9e425c86782591c9521ae0e18b071ab63c447158f95289603644354f1183c63b9412c8f109ab73e3c0754b079c5a078c6ae42bfa80a0afa0c0c9931a6e521c0c78181179e2a64583833106f6356c5ff82d51a334adc68c4d5b8d5e524a0c0c18f06620dec0c08b19156603640788d5a8c2f03647614181a916185c0c081cf1dfe425c0f781e9213e414c0e192e29ab73e5477281e31f45060668c8519065229d41a180f11ab60604a4cc711292b1f94347548b968e522c77f909703de19dc84f425185720942a43c1651326063ca438bcf01e24adc7d18d5b1efd521e4c9818f2902521a30bc61701b24b54559948d839e0b5484b5487968e522c95b8f94a903063c0785155836e0cc4021804122a91f6e3ed8f08a8ff37146bc80f71b4151e67448ecd03d638a2a39c1ef1af5264ea3f94731a6e5204a3c948d13260de414782c9066205340a1815102ca058415a81c303820894a43868525c6205418954878cc615f407a944b290e3a224c9c65313262a64a49cc0328ef0d3429e947693270a3c32c86390ca60b24198816502c20ad433a81a1102a510c4c99014a91b51e414782c9026a5204a398d37160e185c53a8349280a0602a3cd48d28f2524ca4a8c7a9f2f0b547cb5495a92a2ff2a4bc5b90cc95256a4590ab05aa34d2a49c37928fd51e6a3f8379291a51e45fe54918fc641eaa47c7170ff238faa3cd48b1c8e39241989479044a0aa4189548da8e62d1aa45c1cf18f5522629b834d1cfe04e4935548786625214189822528fa250c0f281e31e5952166bd81e31c91520e1a593989327264c4b8834b0a6a51daa40c18f28fd49e6153831284a30d0c1289278a8ff51cc141547da1563c240f4905ea8f744ac6e85479a156417c0f58675218551de34f94759c761fd2a39c1af04fa32d2a38c6190d49518e2ed81fea41b01041214f9781e23e5a725ce4b241a3e8aa25c331062650cc095923ca41b0c4c039920ca26f082c135918901a2186489b93f4a86f059c15a5421805203043065401a2ca05da9c0c3c70b9506be1b181aea26f44dc9d1530da88640528d8c1590591))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8600680ee8e8f081c05b832506c21d1c14d870922ca1ccc3b1822106d60a7c5908dd31b124cd214dc0b7064a4edc0ba84e10535362610395012a3636223a3c207064a39347ab95110e8e1d8c1b58b212a36367409a814922a1546e92d804b2a3301040fc5517867a32d28a8c36522a23152179c181187a063c179472f86b21cba179cbfd016e0c7c10395152a2e4edc270951105e5545ea8a916505e71d8c1b58cb485370a7c14d82f30441374e7f38dd32a030c7ca805515867a0d2c65d53c5a78a1992a89c5230c95544619291650e621b340ba829d853a0882a81d5031a6d4aee03592bb1cd1543e2ed8200a91f523c13d834d0a7a53340c280d1026a543c7075503aa062eb2a87c30724ad540e894870d0fde540aa86c2d9059631f2a85c29324ad542619e8e36aa0f099c140550589160a52a80c7030e121d543999500aa0745dca70550185e20a6411046d382320474369468d8eba1fbc34654f98b3a191aa53cb6b168d52461a6928096d7063c5b55287a306072a5b5cb6b1a6d2ece2cd81ca96d72ecc1bc818116d62b9ca7092871a721abc69a82db038e41840d48baca50f3954381928696d72ecc1bc837716d61c6c1a7820b29221a143578181187a34d419182db22ee1fa43f68741225637440588ea5230152465b58bb306f20ddc38d834f27e950be0b3840ca7eb2b9c9928d3897672ecc69b42ed85da08820e2cf5b038a41b25d9cb6b176609e45d694e1035244a438487330e0644ec05b832927e92ece5b5871b069e0dec17c832d21a21c6c0c08bb30ca64c4461e53f584420bb49408ae697672b9c9fa942f28ee2ecaa17d1290e0644eca668d38a7eb034413886192922529c69c532584163c043fa871123893ebe1a6828a96d7063c69b871b16d63ebc5fe52d5834e0a827d7c65f15ce53e46934b6b96d62ff495b8d3901e218a430e8fae96d71c6c5fe92d516d54c4616d8d34a5ab2bac573907b0fc644eca0a92ef0cb234aa903c59b048d45e6a5e84f9240d2dde8bc871096d706040c78b6b18820b6c69d4b6b96d60b6c5ff92d515d234f4575940527e92dae0c08bc51886185c553471b968e34dc38d8c7a8e931d243db4637925a24a465286371b591c6e38d8b6b062a2dda5d8c63714e92dde0c094e526492dae38d8181065a0dd45d8871b065a0c545b5950116ee50bc0d480b70e061c2489d873304420bb40c79310aa031c6c196837706ea2dac16690d096d706045b591290e0644ec0c08c11031e478c55354ff97ba4c14a7ec36529ef455c8bb4bb1988231fc1668bb0a9e73c0438891e28e372d1c38d8d36a9870c84289812102f11c6e0c0871b29ca530c62a93df06d9530e38d94c2a72b0c8c34693950541530e0c094e506524c9665a917da7be5312780c3290a3245943f2917c8e371c6c69b4bb198822ec478081a91eae0714830471b8e3631ea8e2c34d23891c6ea6183790e36063c99294e92276478c57351d7868a475aa74c3290a321c0c3f1917d9ba245f4348471b830253a4a7294f30e360a0c84b54f3a9d20a0c0c094e529e6304462a8323260a53aaa79c18129ca425c0e78bfca9d3063ca6194f3293d530e5a38d370302530c0cb94f729d253f4a63c35d298e033c1338d9d02820a52a7ec181187a0c8c69c8cb527b34f64a4554fb8ec21fc49cb54c39a6e53dc1a8837b04f2063ca6154f3a9e631ea93ec05324f953dea7b8c7aa9f35014a0a54f7a9e653da9c6c1390a6e0b149c68184a9ef2ff40e790aaa9eb004414a54f383020b3461e54f186ca458415054ef8b2e191aa76c31d29d74f7c1b254e98302539486854e785964342a72d4e518220b5c62a54e5859a0b4460d54e386a209e41bd47058e0a0a8aa01c111003e0064a0154e1830230f2a6fc6370b09536e058886aa91b0924122804b25f54c8e0108013018d498e025804905693d0e72a87609e2b3d7c78a80f71f5529d630f92628303060453a4d4da47e01d40368406913b3d4415e8f4284c311fc7b8822388ce33da064c017001a03220c0c22306a24c8c19986830302536c355864106f609eca46828f04c24e9431f889d1e22058498d8015296122762fa89051a9a226c44e94dd8c3e4c82a46c18f15ce31ec0c093230c8252348f1426186a2139c2778261229d536e0c794d99a722b9ca6bc0db1d85535601180150189534e72a87029c4b389438154d18a7a0d340c254cf82ce5322a66c34d27e9532e200848082630e9409891baa99352c402282b49ce30f1c738531f8afa16f498f80289e13079478454c782d61a1413080cea98b0cec1b254c398f64c965739325175953062bd8668a97f1224a5ec399237552ee36090d0a97311ac66e54b78b3a183aa5ac76b0d4152ce0d1826c85834e341605139a7460d3429e9138a9630ad4a4e81c8a95f01b491f54ada3060722a55c5a10c1d52a631c9014a5971a1c96553239a6e521c99154a78fe24e8a0acc15902a600a28f1c3452501392e29091e2960f2c1c72580f701f63d6277cc3d51df152962f28644a9470c641b554a1929e254c014549fa56e03c41bc8fa2a93b169415a51b186b246c28a4c5392291526e3fc86a0842f085c189549380f60412a45c34106d54dce1a593728447088c53a4b9f86360d045cf54718a421102543c4db0d411cbe2a3815d0319088e0c78a8726462ff4a498ae70d56) (ReplayFast.packedGroup 6 0x44c36081ab12a2082c13b824322e234fc1ae81a1037609dc3018e87a31216f42c241138356254434e8cbb022524b6478892d131e243419083411e020b2c9a1411392a20d740b581ab04ee06043608def022623c4496898f121a3c0416593fc9bdf39ac8b941138d8225440d58277022634fe23f822321c508be1ae816b248611fc111801103723b041179432822725441ae81ab04ee082c1358951035609dc061835d2782462469e81110226043c4a8835d035609dc8c485bd0cd6151c0b484b901324d5269ec35d02d64b2c8c54cbb86ba09dc10591890c3234f465d9171048617ac0d081bb202934f6496898f0a720d04674d4750d4132ee13b820b1c1e03a4073835d231205ac67e92430f6a3e5c6748cba99fb06e4a8c4ce98afe160c3114cbb80520a4c9864027804e0a52566c01f0022031a39ec24305e607e234ec9510356063c674832d233a0d440c08cbb0d7630f413b820b06421cf434e87430e064924a084743a2761fc48e2469d86422acc56683471b621c0c3f8869d0c32462239ec2770c1645c4a1980b1034e535c1908ab315d20d1c14482cf05421cf43a187f12256513a674c27706a20cb464093f51a6d32eea478ae699330a5413580112485310ea1991a90376544a4a8c9511a712bae18b82ec92a32ff44a88aeb1bde25445734c0386360daa5f3c32119d12f761a6945f0fc52546743818f0d863a1c0c781ab0302326419a8dc112a22f146018bff17ba2f9c190920105d925460d58c99066a3704743818f030254544a88c43197634f467e8321241525460c781ab1932545419a8dc10302254460d8c2b19730c6c4c64951aa2a0c845a583212a2a0cd46e0895099333a1c0c7818119322f146018bff17ba300418d917722ae0bb264cc1812a2a32646218cbb1a7a34fc18d94fc99333264a8a943a995f0b6471d8d3a9933060460d8cb9064245dc3d687e30fda32943f8912b290636c48ac8caf1932045c2448521288b496424f543b86362d2a8bfc289059653c24a8cc9912a236c23d6d4c322fe1eb29f2c36b22ce530a743cbfd031e3a1c65a8181187a545418b836b0ec64594a618f4d1a2525464a887029d0f06ac0c795151d0e0cd40c08dc10c6632d461e831706d61d8c8b28ce9a98633a29ecc1b90126080a9b6c32106d54b260d081faa577008c00a8953018e02e47ad4e87831e3a1c69f8c0327ca32ea743c18f03023a1c6008bc517ba3d8e19094449d0f063c69b93e519691186208846708c11d1e3a38d3899031ad41bd470582421c123dbc1b90186091a3a3c61d17f90bce02080c6835706ac5d642ed86820a6e16c836883572d1ca6c81ab032d098616582d3187d06ae3a381ab05e6540c0c0826119021a9c61e950d016e0bb41278c7b0f6e3674068810301fe52e41e3829a8f6f0db43b08745026a1eda728c37f2575362616c8c7c99031d1c13080b7064a32041b5876322ca05d408b87670de61d843f88c7b1ca205a40a58d889ca301ec04c94b9020d362669c8e7f1a4d320619d834119011d1ea6c8747032d1c9e89d87f1299a4e8c06887268e8f0bcc0c082610e8e194c6c48c3c9c6f02640b446dd8dba0db26c4c0b7064a26146c442ed864a1bc437991650e621d9c0ba836b06da0a7c1764d89930234d416c836d0ec645940ba8117029237cc6ce829327822a1e04981688e8f0c949ec8d3889b753ec1b54261a9b232d20d5d4d90356098426d456d87ae16d48c244db996a31ec19d8325030209c461593ff1ca109c663d82cb1d0d0986a6c81971b12540c0d580b729b20bcc13084db196a09c463d429b816e0c9419d8e370ec645940ba802f0ec21d1414487470f6e0464161819d0412016c04486e50dc61b24315856d03a909c60c08271287630fa138c33b059638dc7ab87610e8a1edc09a8a871b3909860b58525016e1a0c0c08631196a09842a480cf1036188430f85850042004c477890b018a0b2c7ab4261830231ec13094e71885098619d835d016e0c940c0867f187a0a6ca4582cb040a3d5c54382710c3209826c4d4d9032e0bcc1ae81ab1b12136ca2680ce89b7536469c8cb5064a522c3b087630fe245949db84db272d3626a6c82f32a0618c46c4936d019d362669c8325196a522c3b191650c6642d2543d25b031201246c4426186821d843b187f122ca2a1c9db41ab8356032c05b82609a7b32ec16c8d3c835753640d581968e4f186413a4571819e099c0d6c1491b3906ae17994d9016e540c0c08985187a06ac6f981a505ee15c469a82d9196906ae61e898506ae093ca88816b08360adc3418f63215605246f9903d05ee0c1c03391f503a618146b9843f0e4e4b2483b90f3234e12440d681ab072d54466f981a505ee15c632b8570a4930d1c29e8ec324920344102826aa9b3540ca88818f0d565362a88c2f32a060cbc5a3919d86a24672a80c517084d1cde2fa93a485e72eb41798737032d0a6e05b829a8ae315c48fa429baa221d8c71b950105354cd61a7837a8e6f060461e873717f945462dd85848e6f0bcca8191510d561cdc1a48ae68e6f4adc10387470e6e1c4430c8ae7229e14a40c351519a72081c1798aeb0e8e1c449778ae685e70bcc5d64737840e1d1c39b42f3830230f41798bfc9ba70b641658bff0ca62f3a6c4c04102d11d1e05b91652a2213849db42f385e6063c14095170e8d)) (q (ReplayFast.packedGroup 6 0xb14a618bec924f05ac342836122e6152418d833d06d61d8c8b294c3124e149440d82c51a25249e18d833d06d61d843b183610292194c3518287195e3934a0547d38c6e06c408981ab0ca61f4c5ff82d921a11f4e3298dc1067a1c1618d836b21a232bc3b146d9848617ac1a1c5a10c190b0e19082c2858b182c1628dc08363109c0d8819685871c14a6142718c161a8c32d92312405096e010801b01d507461b0868502d645cc0a48d9d0a462a620d8c181036230f20a9c153185648046d841b182260b0c0d58637068609c40d58113058618dc1a1930506420dac3b191652986344c31b83210356044c21382c306864c146e0836b0ec61cfc8b2876103021a9c130816b0a921a14292881b0c160d848b986d91b3a03443a283132886081411292030b721cd4982832117fa31ec4bf898304b60a248bf81d10eaa0a8c2708119023a06c40bd434386421f4c46a8dd306da1d8c8b294c3281e0d0c5f647d382923674329832106c21a140b59173067a1f4c4938db128ca2f9c4a982d90a460d943b1873f050e2a6649586930c7a0a8415181a7022e1a8c990820f0be6092c05682f302d124ae1b0868502d645cc54c91a8924f0cf49ff47d3867a052432983210a920d840b586850a4a206c1b583430ec6459439f94c31a2a0b6414382a3022e197c68584c502d202646684287850e0b223a2c2950da3007c00c80ee8363086405880b304961b4410287210eaa06c43e98ec48db305ac8b9814702820a5418992ad041a089491e91bd01260e9402a467181724e1231bc42719690d0e3058dc106c21a140b59173058b18f4351923126410b0e2138197030230f469b8c110cfa0c840898427035608640c0863704c253fc7438dd122b202c405980b502323104144834305860dac3b087630eaa1cfc3f2820527290b0e1448321124e24ac65b91770fc61fa43a287410db20b0c16282a10ce2019c91387d2988353dc62a46378302310410787ad06424fdc31b4c55979e1e6c62a4c4186c21a140b5831328060a52608c113084e24b4599c6530d8924b608980cf0ca624b2559c399090124b60c092c70c8d109e08981ab03020cb4496820b04f22acc3558dc118222c3c59983210a2e02e46d887090f12109c2fa948c98230d54652498993120c4a559c1ab022624b40c78b4723020cb413c81811566310455394f318212ace8c08355065a09e469e8ab318fa34ec1678c7e98fb53a489d8c7d059e31ea559cd3704161a148bb87ed225637440588ea5156531f657491e318f946061aa8ca51a331a8c4a84989804e082c9a780cf0c3e161414a87b50376007c00880c7048524b6089835503560cb40c0892d0d5637040c78ca5161e2ccc1908517017205ec4c48702994b0cb413e837a95331804935492d968e044c0d5892d15312ace191918104921d042fa87e924352a66196827d1a7a06040c78a99188234ec63f82cf1a312a660c08c3d065219f40c7832d04fa34f45598bff15322f3c8bb8289068a0b3c3f187e90fda1d543a0912b040a3292559c3290cfa0d5419686851d0e37440588ea5256a45dc3f187e922761d04559834305120b3c3aa820523012ace559834925014ad6a0292b4a4170d0c9b452018e121bcc9c24defaa0a140a496c181187a044c0d5818f1bde34dc190832d04fa34f40c08e8722b20a7c95b80f1125a3e1a8e2d3db12c53a1e38687ef22ed37be0d5832d04fa063ca4f93349b13030c1214d3d86aa1abc1bd4cfda8c20da2089c1131a7132ee2468294994b37449ba82a098370cd4305948c8d3b09e41a8832d2649044e5a3869d0226065a130cca5183609846084ca5994a09846c44ca5996e0b3c62a4c9984ee0d5c89b495184ee0d5c8c4422f868252d20aecf131eb603f48714153817230aa089c18112a206ac13b869d02260cd40a982f702ba08bc63d415d86ba09dc92b918902ba1352621c0990bb908bea5d8c3d059e34d20a9c95103561a74089833505ee08bc0dc815318860cd413b8181297630f41658cb482a709dc64c835d0416383c92b91891f2e054c9e0422f8356254434e8113066a1b0411781aa99330d742bf85830c4652ca621c181182231547b18c7e845f09dc62185db045d310e1018099045f1204a5c90e2822706ac4a88277045e45c4089869d0d86310c30582771a7d310e0c081ab12a209dc089820b045e090c496c1bb0c8d08be0b5895106ba06ac105822f0d0645cc089869d04ee06043618dc1188618046b9892d02d60d743418c99062524b61ae8277194a462402086230b6e07f2117c69d02261afc4a8835d02d606ac13b820b1bde32ec67e826b2866060413b892d02d60d7435f8def045e1ed43018585231216dc0fd4cfd835606ec0c081130c8d32ee1ae82772312460c65281b9018649d4a194ca586ba09dc8c48cbb1a79044e4a8835d02d61a740d582770416044c341831322e632948b88243037232ec0c0816b06ba082c3418313004e181c300917304ee3a1a65dc35d04ee082c707829319764622652c35d041609dc1358cfd02d60d74105868306260a1c13b818101a20a5400892431b82182ca1986330cf2069c1008c3d00f602c404c94b902021bc48b2873f0642530c1508ca5059631aa67ec16b06ba1a0c8b9820b062609dc7078293231233f465dcf972781044e0d589510d3a09dc0c08cbb125a) (q (ReplayFast.packedGroup 6 0x2afc16a8aac964316cc1d64ab3899a13246454a9988e62c924c4c4c3097632a24a6d49d0c89006600c800d02652416749916729451dae1a0876b273108960b5822503191cde277873712091f6614482368e7b0b5c4a6471b863a450a178c5a50c8d0b1e7e0866f1f610a1e12d89890b0908960888312838b0c5c8a14111858e0442032c33b050d009e3ec8197004e01940e28224858b01049214225a14243440ed81dd03ca41b40cc90e4838b0bc41b0816b004e076c3ec806503020714342865329ca1c6c34483350c620b1411290970e7a418238dc2f10ca61c6a4a9c00f16411c6e01381db0e351f6603281c505e20d543ec4225844a254c6d64571801e003407642258aea510ca7a81ca8447206c2c2406580ca009c0ed81c505e2088c11a8571050608940cb4571804e076c0c094a7274a148c2d2864a844715c4111819693170b5c16d8cb6844715c40e2802703b6529c089827913164adc111498d83ba00224c5c1c504f215c407849899a8e008c0754571804e076c0e282f1031e0a0c112c571044926067ed8ff503c23f4a4a9c01503950196178802703b6019414181c50ca6065c112c02703b6060438d8335298d01960e2832d05e20d5401381db03021a14a5389890c62019411a822503964e9400884ef26f5088e23f82231302262a032c1c5004e076ca538279031e044c0328953256e03c423f8223001207a4774495381e2262a032c2f1038a009c0ed94a7031e09e4089865101e2263495b847f0446254c032498d838a009c0ed94a70226262e95b847f04463eaa4c4c65305e12606004895383ba3e724a6c1a920c124b6204848092574f04040492783f6310c0fc473d83c219d4865411182220a52399c345271905f6190851302f91a360a1950a85e334e40c08c3d05e2071439981130d191cce1788cb51ec634da383c31727e51a3665a8cf706820c5c4c645ef86424922178c1c50d1a044c67b83211b621c0c89d85ef04160d4413c874305e117be5fe834b0bdd1a3639e94a68bdf4bbc178c18f15cd0a660f08f2884430d2c97741c5830230f4110873d06c60a140c08027175a06a405b81c484435384110873d175a009c0c081a9038e4c4483b421b863e086c14c868c84431cf40138cb5175a06a41108b6a854b17bc9444221975a02dc0c08c3d064218cc68990b502421c2438387330e82088417882a4921b0cbc1a78c8091ab0a2416147d384b2428239ec1db004d0a8e18b82a28d230c7434844278b82161211bc207063e1b32118c7110e7e0a8a0d5c34d0a7a50dc92b415386364572089c3351b81009e5a38427032e08c40a981ab0226109c39e81811a321a14105835f02d6009c3e98261058a09dc36288d5046e11fc11190c891ab0d7c13b9188846f0cd411b47d38d4e34da39ec113084e08c4344873c8e9306e46c4473d8d465062118c4270462065a382c94d250118de89e94c4846306ac089815304621a141af816b058a033c30f82770e0a37cc31b82f7131e370495d4705830206ac089815304621a141af816b058a1c1419a8d368e0b05ac13b835f04161a144c4463784ee082c7078df32642039c17b81bb0f6a1cf2162d173066a262a013c98f004e08f619a8312846353840d5811302a61eb42a4816b04ee1a1469f91c5130206ac089842702a61a2431b831d0302033c118823705ee37cc130863729ee0db2118c0cf04ee194c11888d50676242c4868a74846309dc11842378f6a29d2118c1bb0bae07ea0a9cb47084e065ca708427046e06ac0a98335062a044c3628653046232d4982836b0ec61d9c3e986f3066a1b1484b819b0d46194433b82c5219e0804865823d0b6602640b3816524ce3d5c7f3902f218e02cc05a811900ce3be2118c11302a6109c11b81ab066a1b143298315046232d4982836b0ece1bcc162c67703fe01ec04c81651b3a0344a5c8104846f08dca7042398902438a11bc1ab0226109c0a98237196a0cd418a8239260a235211cc6530e0a434419e82d917fd08de0c08c3d02a606ac19a8315084e0b1411b8cb5260a249a11bc2c502a606ac11c82370226152417a86a5066a0c5431b930506d61d8c8b287e5298645dc68b81d10ce3104c04042c58356054c19a892c850f0b2c3a441d18a42112455984468363168c3254153884e065c31b831b0362044c0d58181058a07440a98bc483a30c6c0e8940f1ba64c1a0e8cbcf06360cf433886a706d61d843b191651b62519416c81d118c60a247268a9883a30b6418d833d06d61d8c8b28db112a62f9c39f836102920a1c0e84671867a2f3c18d892b0a462f9c38491650de61d8c1b282cb17da19c46314bed86360cf48b2876306ca0b6438486f30ca619c467c4bcf97fa0cf418d892786d61d8c9ef91651b6233ea162d4e1022618dc18d81b1035606041629305124e2fb45e782cb298a1d8c9ef91651802530c6084bed924e18dc162930502260c6c0d881ab03020dac3b1916529862fb4608c54902d61a14292881b06c245cc62085b9265602640fc81a722fe31ac6089202988307ec63d81a722fd30462098def28852fb618d930506d61d8c3e987611c9a4f7c63f828915331a8ca0549278356370431b82c5260a0c6c0d888d586d61d8c86887d3859638ec63f42c582d6044c342836122e618dc0d8842703561f4c49388d51666374c1b6876322ca) (ReplayFast.packedGroup 6 0x94c73792990f8e4a0c3924253878635840f98e7d1dda16bc34381a1070a169c2138e7304a60f0c6b081f31cfa3bb42d781db0d0645240db823505e23a0433692a6a29306841c286870b4e109c73982731bae00bc9f74eed87ca0f647378e731b0b17049d44c8788460e4a63cc6870d06317262fc6870d0a355a62ec235295507360e68bcd8b822f32392c3e50e492f361c386870342095e2d28584839b37d40f9830b060a0b241e181db039a4ea49848eed0d0a317412b8d711ab2359415e86650b1619b40eb425798ba2f3412b4c5d8d0a38046fe8dfb273a19ac33284a10cda0ed49519210979b0af45e687d501aa3a9a5e6c6850e521cac93892832522128433542578d0a38f471c8e350cca162c019866d22d507361e18eed1bea07cc0ed85a9039a38f46ac8df11c720f6499d83d916ca02246c2802f046609cc6e74253a6721f020e6c5bd07863bb46fa830b060a0b2434281cd057a094c12b866684a713d427d84b8839b13d427d84b903b616a497f862b0f821ca43a7857303e60f0c34386830d0a199c3368c5d04a6093c13b860f039a2f346b88d750b8f16242e341cd8b520f0c0ed81cd1ae24a9c6ba41cd8ae616a48c281cd05bd31763398eb284a71a1433381db0b524bfc31587c10e564a0c394874f24e207cc1e1825304ad2f361e181db07b20b7c9ca82971cb9073614b802b0399095e3398e0484a71a14333825317a20f1c3368685190e18742e68ec884a71a14333866d0d062f341298d771d920f6494882e118ba4adc62f42538d0a09641298257229212a463c4bcd89522f326fac30b060a0b241e181a10402166c6fa5309a61235941eb8e8ca6130f241f18d689beb1a1c27a86850b724c2433543c383e20f0c1e38df526ca0f5472b53db87aa39ca6fac1f103ea397a1e1c1f503e2397c1e181f11be94f560b18dda9beb38b43158e4f01aa05946fa43c383e207d40ed87c11cbe0f0c72753a98d0e06841c285a70b094e762d685af1c714e567538e95079a35c29c6d33d08ee4d128a5d14b1aa54dd653085f714854d6e153935aa6e316bc2e54ab18cea191a38bc5af15610b9e29e834b23ee187438b949a84bb0cf41b582e704b94dbe19f853123f9467e342919ea6d30cb478053538cea178a99ac2d3298948962c99224a64b0c2418182c8a11f318c847520fa41e49ba988d31107ae0fa488853119e560f3c7934efda8fa078c0ee8efca5774aec88883db220d4aee1d883cf25754c3e2098446a61b077485053079f7e116c88e5305856e18ac93752ef83e64b92976c2331cc94b96119930ea59b152c23f52c788024baa91cc5b5247143e687c83c921e54aee88583c922214ae69ff9124a56f0d0429a93a91de51fe629787f9272d42e62638ca6a16742e41e490b2a56b14fc9be52b389e21582954d05d0e394a3e1a38e118a5e3842912d225072d4a26196936ea4ef50043d850898a3a4aa42b0507fa1120f2483f47e18b3a183434387e0a4d706bc9668184a44f16ec93b436786820d9a3b5c31705b21daa90dc5ff2639480618b829aa3c30c840bc4eef8a2e4f9a5acc05f16b1357e0f68d5e806300c477751db868a4b928e2c673248d460610991e0861b0c3402c85f505f609228acc03100111d2e18d874a97ab0d0419e833b17a9455e193868e9a1f0c940bd4cdb8a5e14c453d4cd59a1e336c25d8cd49a1f13042638d0ea287130426389608e971d2c0bd4cc9824a3322572c52f0a6214ac57250e58b460eba85ac52f0a6226fa84fc0d9283d41d63d88550a0bb005c00680c4995f32bc2a84aad887e2ab282ac1ed03be42ea59dc2150be52ca659d8b2709762ca259dc4c709822cea7e0c52f23f93ec618d91fc98030c940bc47f998021fe2708ce110aa13df629793969ec714bc1a091fc9def068477b4f3786620914a0682489e2f0d047a04b398a16142459c412980220a4409494b09e1f031c0e0937124c5351e2458d469e1b14347be4efba67a08cc2224ef9863605ea77bc1a304893bce18e948a9a7f17d402c4cc9891a34fa37fc6ff02792a660a88f10939711d42398cc5099233224e4c9cb15322722774cf0d03c64272762c59925c13a1e65080b914612b661a08be695ab2b6426184c915a92b6656c84bb15c534ce198928e9a2334cc26184c91a2134ce69984bb1a4537be29284409ba70c6c9f04dc1834207fa659c1a103f101560de8054991b32342668cb29b130a3c1ad82c89a8f0a4479b4d3f85224bb269dc33f06d527b65ec8db113d9346619892b89a2f514487e4d0b80924e7267dd1651d252ab62cf92b294df29bc5568a7905a629b2668c12b00a932de0388045013532be387818499470114a1e42bb8d0a0a3c15d4c7d80ce1d6a635cc6b18fe31f40f081ed1de531fe63581ef03ca3bca63ecef703ce4152635cc6b18fa07740f48ef298fb429c0ef8f1698d741d482e81e31df5318e0c48168939711d423789ca98ab315484b909f03de3bfa62acc551e1e07947854c5583ce078c8654989931232cc2648ca29887052c25c489d913a3d5a620c0731e2130468b99353062530063af855097db455c1b64a4fa7aa293c2668a3495e701cc036816895b72bcc2648ada97cf0c748ed85fa979f06dc0fc4b6b8af2191237acde1063a1bd255fc5510e1e061a559cab31952131c6484aad85ba0b4455b4a6f94de)))) (q (q (ReplayFast.packedGroup 6 0x13b42d29347231a512c6eb844918ba363a6a7c0a1198b07bc0f28d5898bb125c2118cc4814329b402b80730b4a4d1c3dd8c4f18ba02846eb81e51b9d3176039805714da4d1c2d287bb189e39bc0f28e34814301cc02b8a6d268e16943dd8c4f0b5a19b42c580a10f55313e3368e951bbe125c0b28e0109521b3c2b19194966337c40f28df8912718ac343868511262cc42c285bd1c6a3a6c30e8e68981b3a040f78d7496cb3b1c63c8e5e96b30de43604a6d8cea166c03992e28f7701cc3419347289619121e8c61d19c1094e03984ff09da31e4972844880af015c12983c707a24cf498447a980e613fc27684430ad211021e8c3d1078e01cc2f1805704a601cc31d927d26110f461e8805704a635c41eb8ea687a3015c12983ed07aa35a20ecc3d11ada0f64751405784a60f1c02b81d904e61e961e1907283b3015c0ec83cf1cb507661298e5680af094c02b81d91d4e1eec72b41d98f4a01bc1298dfd1c7201b46dc807309ea0c1418581d9031a079415e82c90a9b271c06d8a6c80af0f5402b41d984a64f6a02bc7a500da01bc02b87a90f7638f47008b59049e39f42da82bd03b21ca493881670a9a377a5acc6870d0a2d642de862496b336fc22d8ec88f771e9403683c700e60c3c182859b0fbe09d4240819505051ea63d2806d0f52397c2db8e6708b636ba3d4c7a5003a1a1c0d093a90b0a166c1e48e948f4b01cc022867b878e026a243c19b1ca109ce13983db07923a8a139ce8d079e3a42129c3c700e6094c65b82728797075472f43c380e613fc276895f25da111a129c3ed03aa094c6c28e9486fb31e472942738342094c6b285a7070e3172129c3e100e607541f18d71078e32da0eac1a10b36075a0e9c03301bd07361f38d6c821b1b8c94192230f8e48e42e684a10cda199a039c3c3039a094c0ea837d090e080471e83cb04e63a549d485bd1d92074c0d08687070a109c7538655202a0f0c30d845b1b7e01cc08693508c37116c6df8ddf005e15b4127908e84e7074c1e1838d006619ec40086e5234e1e94763858f0c364d2c1398dde8f4b1a1c34182350c2a09cc20d8f4b1bbd19ee1e383bd2729186e019805d03b608cc6cd842325ce0e4a0e9c05d0786076c34285730b4e3a5401981d31d4e4e542da861b25fe0adc33584a10ef5074e74a805d03b61a1c34283bd096e0f1c33582b70c364bfc0e985b3049e1894764461b806649ea1e5c1cd0d0a186c1e584b70cc50f2e24381d50c364ea471e83c303b63a9c9ca86850cc6199425082b70795186e1be81d5090e38f402e83c3040207340ed86850b5215f42e085bd1d4e3b242eb8667056e4bfc39592830c36366c1eb8b648c373b24753861b08b636fa30dc04b034201cc052802902b247b22ebc4a10ef6116c015802d1b7e366c119925a890f16e424345338d0a1aec0ca86bc8a1f30346278c19059e3242243c1cd0cea1a1433181510cc90f2e94a923886fb07541e18d7103e635720ebc687070e45420eac253039a0f0c5ac81d71ab235940ea83c51ad10ae6025823324a107561e181db1d72162c1e5806b06fa16bc0cd867b0d0a1f0c3e091a70c56488c0ea92ff076a093c15b82b9094214cc9528d7708b6115430d8d4f0f7601cc96f84871a9600e41ca83930a1e1ea43d241d796b20f0c2e18201039a076c6fa81d70bae00cc2c5916a8baf0f642d68e351b020f6402f85ad0d0a1f04315922303aa4bfc1da824f056e12849528e9b08b64d5c6db41d79bea2d640e681db0342175c71a805d03ad36069538c791d31075e74686851b4a12dc2e083bd0b0e19ac1e382b703ad175e1298df503b6169434381a11b020f942c580331c724dc43e392830bad37d633782529b4b1a1c7468d81870e109a5acc2530786170c1008b591bea360424e8f729b0319bc1ec805f2752076c6c09149005e37742de844f1bc936069d48053230a00bc6c08233086e49446d285bd08b637928c2c3d900be452604492830f8e17327b9c3d900be0ec49d485a90b4e014c2e183c303b61a0c1d7933d0c8a1934205866d052e06dc1598437086a36047b98089230a1b9c127874f24be0a027b9ce410b1245aa6c0c02d005e36026facb590786094c0e68d5900d60f0c9d485a903b60f5433785bd1aee116c2e68d4f0f8218ac911926f03aa4d741da40e580a603925acc5a7070a0f0c34381a116b2109c6b44b598786170c1008b591b67361463c8eaa96b336145ac4c5d8d0e109a5acc1db0786170c10093a91c7216f47578b590f821f1c31592831d4236e41f68b651b2a08cc0528f7296b30fb475645d787da2002129c1cd0786076c6b08e3104a639bc9d48c5d1ce616ec10093a90b7e3a0c2dd8e7d00ee014c1c281a10bae1f043e3862b25063a846d983ed0896375c0868029014a2d622ebd3a90b7639f41f685d698bb31746fa8e7c98bb094c73793a90b520f0c6b08e31039a076c2e18c5d0401175e75685d698bb0f6434386831dda3ab462e8e809ddb0f6402e86850f821f1c315928303aa093c3148e8308b636cc03992df16b32d946c7425384a639cc6fa8e7d078635840ed8b589beb07cc72742539c6206840e683c31ac2017412945d798f23a02129c38703b61a1c34283bd096e170421383c70cd6198c2c385d7056e19b40eb8e7c839b0f0c0ed8df503e607346b08e311cfa37e402e85af1dda) (ReplayFast.packedGroup 6 0x38b40f28e4e880f39040f28e8083ab0fcc93340c988c602849a283c30b4e021c91580c903a90f2e04380bf014201cc1e583ff1d8e257c72f43cb88c60284039927d267a1e9431d85e31cbd0ae631d85e2810f0ae40438bcd1cad0ae604380bf1b660282043c0bf08c602849d480730762021c3d2895f0572113c76842b98b6e102a043c0a12752021c72f85b7089e399a043c0c91aba170c05f807300ae1a1402f8d5b057204342038087005a0f2a203c0bf00e603f41e5ce630ad2362a086c6e3260a043215cc44f1c89032605085bd275102fe05f80c91aba02fc1be8e5700e6028473285f5061e0bf405f824914da01cc050927d00a60e1418584fb03420ae21bec07301420fcc65b42b980da029491f91e5287e342c08a40bf8142118c1e1934500e649f427a84ed0d061a1405f856106f2095e31d86bc817f01cc050927d08c60f0c9a2863b01422f349d485bd017d074e27a83050d0a0c2c27d8165059212e433340c980f6118c05093a903a603241e582b90816095a15cc5b703ab399c2278e568193028423187a52752169c1c284f509da1a0c34281a1019207542db85d1017e1bec2b040c980f61a1c06441d380f6118c2e181d304af028402b80730f4a38ac595425388da27420e9c0a1070a06842d3868700f6118c2e180c9884e102a05fc6850d061aec76a844f1d65028612b8e5304a6032402b80bf0142075412b8e5f03a6469c3e18b6484af032405081d5017e094c02b82571d2a38f4019858f083a01741c987790dd60ae404381e31cf90ae605081d5017e094c23187a901f603f46df82b91b35095e06480bf04a6118c3d4805700e61a1c342858904ae38d40f38ead0e2e1f04127862b06fa10846c9918d057215cc6db8ea10c5a3a6a1bec0a103aa02fc03d825308c61ea402b80730b91095e12980c9017e015c0e991a70f863ab463c80c904a6107423187a900e62cd2064c0a1070e1a1c0d0837d0192095c76840c986fa39041be825301923a6420f8d9f0142075476380bf0066118c3d4805703ce4c4c6e182b91cc50df6064825308c61ea403985690c2a224c1be40c9817e01ec05081d504a6118c20680a103aa02fc12984630f52015c0398b250192185476381e71c81032605081d51ab602fa050c25308c61ea405080c90d023aaa064c0a11d1a0324753825308c602fc03d84070f52015c039841d164a07bc73940c9817e0284746803300f6094c23187a900ae1a1c0d0859b01923aac2c7841d07261dcc3e6844904324ba475785b70b0a10144a044498b3601cc34381a125a60054a1a40c984a6118c3d48342817f028405f81d51cae02fc05081d51ad2398410c8e8d0b36094c23187a900ae01cc0d08615231a3aac6ca858f083a11243b987cd0d0e4ba475785b712ae161205fc25308c602840398bcd1ad23a9c02280c91b2a1ba405087bb1d56011403680bf1b7103263f5804504a6118c3d480730466032437440bf84a60284746841d00e61a1401c8f2f01f2027c3b986ed017e114c10c94ad1d5d1fae0508e568f77028412984630f521a0630a8e5684af16fc12b45c9881a2c922d0c1650229094e0508c4f0b92094c2d08ea70f7635c22d0c0730b3607546b48401260627bc75742538b92313c05086811d4e16e40508e730b36168434381a10b0a1fac72b859b01423a340398253231a225c2118d948fd702840f18e388d031fac2e481d51d2a313c2d080330b1e075402b80731cfa38f440086e5234e16949a384490d02463479f47eb83aa397c2e4c0a10b921fac7468c5f1d351fae2e48c4f152a30342d080a100ae35a471c939d1ce6321c33787eb1fae4f546fe4c8783ca38e2606c6870d0a1eec6ab8d76952b17240508a951d5e00cc05080570d0e1a1471c939d1ce616f498c86248e2f079c02e8716952b172462f8e8303de0e1c02b80730d0e06842d293470b0a37942d48cc68b93313c2d085890b86015c2d58a95181a394c6ae8e4f1c5600cc64385c9234e1f1c9418d80981b313c54a85ab0b42303464391a70b42162405080570342353c0f785c90f8e4a0c6c285a51b49361602b80331b031eac4008073268e373a6a7c0731cde1eac9a38dd6990f16ac2c480570f8617247568c7983de38c2606c5a10b12015c6b08c0d0f8619bc2e24c0d9aca16842c4805700e6469c2248d4b0b4a46325b2cead1c592a562d080a100ae01cc3dd8e8d1ce619bc2b387c3234e1eac9a38dda93df011430c805700e60c3c27a8305287a026c71c8db904ea01bc12c89ef031a036c54a47bb80e6321a2d0c0a10b423aac63c8e568b4307545b286870d0a355c2d08c791da216ac6068e9900e64d1c3dd8de30cda3f5a606cc7900e63034643c3f7196d16861c386870342398c2d08426989f02845e68ea2964f1a1c2db86850c4529b62288dae9127107c6c546158d0e1a0c2d082350c291bee1bc86bc889300e464343438d0e1a0c1a140a180e6028422485ad268e1eec33686fb1fae19cc6f446fb8142015c73788931bf61bec71a48938b4a01cc9a381a100ae29b40508dd902ca0ec42048d6500be494c44986e2889329b474a80a10762015c03993470f76512c6ef8497164e313c20440a194da02842248d7118bb39f40f18e3c8f7716943dd4449814211246b281e71c6911266a78a6d076202842048e2b18f2303402b807309fe)) (q (ReplayFast.packedGroup 6 0x36846d186808df709cc4a345f790e2036446c45e181b6216a24ac9570bee22fa213c53f09710d0e1a8922c84e7109c1e7849504e61f7c1c283c706861d3486a4427878e1bec24a8385070e3a2c7468427092a1bec1e3857d0aee4ca43ef4495878e15f42bb838707920f841ed82730e2e1782139c27309291d362be857725d51bee1a183c7003a005404d86fb0fd6076c1a18387070a09cc3f9910707c205940b391132092400c0fa849720fe42cc3f0829f142e0af4266874c8fe7076c1c38385079205940b390431ffe4fb485947eb870e0e1487c46fb8982131425082730df6261c3198457131d1f861c3838512c60ae44b847df870e0e143ef910507ce440a3efc3d5079e44223e2c53f0ac11eee33980ce884f109c24047a987ae0fb41f191048f4b1514281477b87920f5478f4773807e489237dd14312e212f44b14343878e0d0c2408385070e4c241a186fb07920f5c6b186808ecb0f8479246fb86860e141c393090df6359c34046fb86860e141c3930927ba1a061c4838b0d0115662988345195d154e28e93c888af0df4139867a884f0e241c585530ab2140a139c427070e0e1413986fb08ae157c1e48eb084e7109c1c3838504e6157c1e48eb28df70e1c1c48385071618b495d86818ab615542814427870e0e241c2838b084e118c95d855d0aae09cc22b85028cf70e141c386810cf61bec1be871707b60d0c1f3910503ee434a38bc343070e0e1488183e1221e07dc86b46fb86fa0d0c1c283cf07920f5488481f721a90d0e1a18387070a1c5a15fc3e5057d19ee1be86fb002a007433d45e18bc2443a37dc68106fa0e1c1c286fb0e2f1c5c78d83cf1e391c5e1ed83c91e451bee340837d06870f8c1a146ed865a09f469e46cf833a067c366468186fa12561e3848088f312543d0437d8d02112c4b384790d9e0df428c868a8dd30e1c1c285db01321022340c37d0a321a04345c52d0b911a061be86cf084f1a042af855b084d1a061c2910b1d223a3c316437d86fa251a2b3c34106d10f2e04c85de86fb118c2b3868b06fa147434087ad0796258a345c68b12ad1b3e2c0857d0aee4cb2345c46710651a06416818111e118b62ab855d1035159e231856709360f2c30dc9750c2b12ec4b345d792c2130c4b4456788c60e141c3840509360df427381650ec9126e2368465104512662a38c4288f30e141c5851b1f1e127a1bec389070a0df49e4444b892e506a213c3851d3a3a7c2aa881a87970e241c2852128e20df622185f529b50d0e1c3838507d20f5c88142e38802178a15cc48928ba4df2091c27926d10436339859d0d26191a064d38b093d02fe86e81eb219102861ff85990fbd021e21a859d074e126c24c86930fc2154c23c40738b821f5a02bc0a1010e032402b8491017d015e064808701424ea408680c9010e02849d480570b7a3af202bc0870192396c04380c900e64d1c6ee82b9014249f414b8e650432015c976895f1b323aec01a85890ace1f0c3e387cb0dee4a0c97481230172001408580851bfe05946b642b9810e032405093a91cf219bc086c5b91d6d032603980a124fa169c34180c9021a19b432282e307860ae420342e3814201cc9a3805707fa0fec1f7844b01420fec086866d01920f0c1e5410d884e0df41a1810d019201cc050927d268e021c9d485a900ae0bf434186850616175c4a68655198a0a5c59e86150c362d045a1850d05c5186e25d8181139d18565a284bb16990b8e297855115b21ec417187e50e9e1a2c3e292a68baf1a0c342863b073233145a48b5716aa2ce429785c98aa2112671d87b0884f0df41a1810d019201cc050927d00ae4cf431d8b2d078651ca1bec343021a01cc050927d00a6015c27a830506160ff46518cb701364cf431d806f165a4df41648b31031a336462d813914e10d0e0648073014249f4029805709ea0d0c1fe837d01364cf431d806f26fa0f0c66c8eb3095238121a1c0a12752169c1c2868703420d0c21385b91d4d0d0e0868073014249f49a3829727520d0c99e83fb1c7a377c6b8802f0fe6078c9078e010ef60adc25085bd0c363b221a1c10d00e6028493e9347275216a414b8057092218ec367834307f635c470085bd1d9238f40f1920f1cbe175c15b861a86870434064807300ae2cb41e19484821b02849d48343021a16e473e434380e602849d485a900a6015c1fe8cb701364cf4739806f09221b3c6fc410d80e6028493e80571ac2043473983ef1c624cf40f3863b165904366b08073268e375c02b86850219032603980a124fa4d1c9d48057271a18ec224907307fa0fec1f783430b9218546eb8e811cfa3584739802f01911856248854b0c2a18b46ba84d90f3a16f43e385671aed18b60f78b4e8c2b377c6b8802f09b21e7c37588011c7917260398057014249f49a3938d0c76112483983ef07f60ff4225855f0795112e3428dd71cfa3584739810d9c62112c0f3810c889311dc2af82b919be101e74483cb8cde3b321e1c6830d0a1aea064c5a90b7a3a0c718856703ce3bb49f78df8817f4d141e18e5a810f0f2c05f80a100e6021c203895f0891021e0648073014249f434285c9010e074e31d8666810f02849d486570b82074c04345c981420f2c05f80730b9218544af866f1d0118563378e4e8b9302849d48655019201cc02b8b2d07322cdc23389d28893) (q (ReplayFast.packedGroup 6 0x15c0f381ed1c1107361f681cc87a73adc764844f1d4d07660ec8eb71ae20f4c75343d187a22f821e6c685079716e433143978cda1922018c0571c523a241cb8d7b03d200c41e683cb1d9a16342038eb3077a38141f6805b0eb63922203c0571abe38a21e5c0310cea0f2a1e6c66d0796101a018c2b71d12015c71483971af607a4182830b1c920b241de8eb324de1cac9418030872f0e5c73543cb8d0a525a1cbce8900ae38a422b83cb079a39241cb81f71d9a16bc33783e11d3e1dbc76985530b8d0e5e72483cd1d1213d4182830b072e01b40378dc71c0a0b240c682bd0a990e5e1e684571d12015c71482fd0d060c2c38e809b1b46495401580431d3e37a415a8593142e0a7c3908b13138a02e43bb844b072d0f2e74480571c520f2c724857d1d9a07dc9a9457d8afa3a2224ac5730cc5115e744805708ae1254a3c8ecd1c9215f602b8e290b1a16bc33785cb0aa71f0c3e0807d0c56477c06a8de902c6381224ac01508ae3a2402b8e290d0e07dc72481dd112216e42cb858488af3b0422b83db1d3d115e760845703ee011c1e790791d65115e1f38ecc879b015c7148e8907970774724438b88da0dba1c3c33f063614349ff817a86fb00541248245014a46fa17cc01506ae082c147915f283a05bc18692630052310413542ed860e0be415a4273802a333c046401da9ba005600e89850afa185417683870716005443a84c30992219c4308545097220b40b087e0802b00744c2857d0c2a09cc1e685310aa6143422b8015022e44948b287b10aa2118c4a54015803a26142be8615002a12543f0837c84e700744c285310afa18542a983870716197c2a284b9026a448c89d87610f5e09cc1e584630c361542139c273003a26142be86150aa6252444988fe90070b741b6461b803a14344c2457d8c361d842a987d30af9186e00e89850aa615f43f88f7c8afb21042a982ed11020cfc00e898512c220ca176c8bf0c36152c2be816b0aa60c6c22b88b510e2200c34185230fc2206c32081170a8e23b4892912b0ed20bb44be487188ae21c4401c80312f522d622b84c3133a21c62a9861b0a9615f422b887106820c6c3f08117257121c64d48633134920ce2a98823863614343f5c46d23f9186e0c889851006186a3e9c341180517de36181128afb261400a857d019e208c30a85230d89159e18d85668aa724cc00ac18f0afa00542eb88d9032a261443885f70a1a14c41a4818722761ebc2a9474d86aa251a2a9c195130a21c429885530aa11bee7d387d321d1175e1a882792311115629784548b9f1aac8a745818a16455a2bbc7db03be07b4861420386f2080a24dc5cf12ce0774a3d44958aee1faa1e6c5d7099212ec4bb4015802a118c0ca8985031e20ca1c4c50d0aa10e163a191a2802b0e2400a40cd879a444200ac6fb070a0e1c201849b0796005433b8494802b126c1e58385070e101473080090b0215dc30886b50029008e10f90de802b00541c28023223603343a688b51ee112562c085770c2212524bac0b91eb1125624a911a92e34c1c888496d9e56077c85f449b832a126c4c247918696187406e8790916b087c45a4957861e255a4b3d09703c2432a45fc01d1309125624a899c906720cc43888bf01b63c324b1c6ab0225255e02b82448cf74ebc611457d8b0215f4311801d12ae19ec4ce495792c6255c00e896692d34ee47494967832e11fc292882292c7115c4ce801d130a258c7cb86ab022622fc9de883292c7007423f895692c314bc298888092b7015c18782fd04f209124abc01d130a3e5c30a894b87961bea4a3c32f0d560dea1e5c387070a0f2a4a0d169030d0d0e13c8342871316042bb8389070a535422184450a4a183a1e5c3cb080917de2fb8832879715f42bb8387070a0f2c2014939867e300a31bc2cb062e18dc8eb49158a1a245230ac65108ae25d44ce86330c29245618d936e87b30f6478e48f1867647fa452c33d06d5225e19a91a891270b4c1b6487b88ca1542411c16b1045216e06e8f0c908b1c4441dd165277d20b622b887a90471a14a244803870e0e2c24c473b840e038c39d480185b20db23f9c6c3004d1cce14482cf0e651fae32387e1870a0e2c3efc523093d1d3688584231ee11ba61a782c88d0311848d987028c5b03641a48e188aa711b4419445588e615421bec93906fa25b426489a3097625ec32889a9068214bc33f83870cb22454139894b0dd222941688507070a0c6ca6287610ec61fc48b286a1224a124c24b87a108aa43aa1bec37d0c76268a1bec387070a130c4bd812f0572052c0a8813510f6245418d9123227a4cd212ac70d1c050076419855304aa1bec200837d0aa61bec23b855f003a18b4340918f28fd1a0634186808c5b1a0c00a92410d01154e1c4837d0a3e0e143168443004600542a9860b018918b62be837d0d0609542bb8387070a1d3435985dd0bbe10140fb862d003a0054920808c88b71f7c22d844f1f391f7e85e84511f411d361be851f0ac214fc38b894304a91c5e28f85410d5215822f0c279232d0df6139837d133909561c283870df6100c2ad855f081211dc13985810aee007401182f30e2e1a0c340816b05f62c5c04691a90c22361c12a82190132200c42293eb02d60e1405c85e11b6a28cc6d34717870a0e1c37d840308ee102401182f308ae256c41d80b90abe) (ReplayFast.packedGroup 6 0x24ec1658916844f23a40ca81a5059205840b2863307be004c01080c503420a141138c7f11aa22644b7c1211e75089e2bc822687bf006c01080ed07bd23a60ca81a5102220f4165833f0a7a203c1648135030a18cc4b343df8b0615fc0d18cb307be0a02145c8e70c660ce40ca896f10220a2c474496f91ce0c5c319833912ce4ffc481865306ae530c4b788250442233a4b3c711227645943b0936d11d1240e47482cb2986240a474d4c3124112ae25582cb125d239e359863311d206540c888e31096203419f828b101a38cca3388ab0226239a4b0ce8922e525660d08959053e37ac15e8e0692b3373415e8dc892af212c06c88c692971b0c8d449498cee177a4a3c2f50591235605b8882918302dc460473985962352394c0930bd706e40fc430b8b76387217cc46914710a9e9ba89e282e70c2c0b9835104160cac184826d06f60a9c15a81a105f24712185c17306a2456c699835106560dec153830b041605cc13585d7014a1674349820b0bd62bf457987d08c2b182c35d430b86a20cac1bd92f3267e175a153c20b02e60cac1a882a727f20c3418942a786a2082c195837b04da0c2c89a81c3036e0a9c33b9228854f0d44105830b226a0cac0b982a70626185439c93fb06f61ca42af91d312591ce603a826a8e53082c185913506560d440b982a70626185427787290a0211049fd81c30092102c09792e08e530d44105830b226a0cac0b982a7062605bc787430b86a2082c18586090e7112763bd8f1a877b07bc830430b86a205cc2fa8059041609b42f585bd0e5105ce1a8832b06f60c2c341830f0d0e015c01882b502e6255c121859d077a191455686790c1a10eca1743bd86560c2c02b82b506a20c3c0b989570b3a045c1bd80310d0e1a0c342863b093a09b435d81930abe0ef4a0d8877226e269a1dec53310ce16dc2014173832a0cac1858057056a0c3c1a883bd02e609aa1dec30b0656015c15a86870d061a141a8837b22c652dc1de894700ae07ea4a3c1170d06251c0b38e2a928f506c5804017802e00340634933851e495a36dc33d12091a0619f9349213d138e3408db08957315c18d865118ee1ab42a08ab50a6e0cfc50d92810e221c54389893322ca1b6c3ca8c6d28ce146c632856108c611dc62c80db28560ecc26f84e302f2045c2558e19026a4752499c65118ee286c35685410e224594a338c650a3a158423b84bd18b124ae7e384a91fd5084e19f831b2265046e109921a8203104423386f30f121b6c080842508be01ec1c6811a91ff165c32248eda9222366387838a917f196c2994567a262159a43ac531213d1c9618e9358847f150428f854d0d4908b6116823f06251c6e2dc853284cb21d405085b703ee00840d081a5002615e42c192c704ca1c945938623117e2364a2b8375050a0cd4436882f0a76111406d88ed12b21c6c48d48ed88ce3ef47d984231e69236617d92ad018922fe0d181a500420c4c2778501006e11041798d9112a922d6013882a912325bc936885c90eb07dc43a426584ca0a0c1aa862491030254048802890eb19d47bd472583ee01b413392c504fe0a0c196924c8967162c02e81e70e4a12cc9b84871866a18c48d486010a6515362de91a90bd61532433c5eb0b7e14ca430c31d1a7521060d78e171ba120ce33482bb0cc520b62f680a90831005600a8d1890370054a2947e1802a24aa3e8c01518211f0e00a94de84e300541384159802a05623e0c015287d1e0600a94a88eef005453a475b802a2ec23a7c01527811cae00a919e8e53005499b4721802a3e2a38ec01526411a6600a931a8c3700546d64615802a333a2e5c0151381055600a81548b8f00548de45c3802a4f1a2c6c0152711161600a923c8afb00549014553802a1a622a6c01523d114ce00a8584805300540144457a39215ec20c43118d76009a0e6c0710fa105ce024925a810f011c1d4403182e6170c0188057061e0c4417e830b0896115c0ff8533039a15341f68d5507c235942d18aaf010e4ccc15a8d511aea352c125829f043e2bda2a6c3ed1ac114ce0b985c300ae115c0ff8b2b0897015c299844b1c2514ce02b81eb03ca382227ac2cb2989115e0b9803102ca115a276c673288a192222bc4f50896115c718866f0a66059c6e74457861613d4225805705fa1a0c2d7854d02ce0ad422b8dd700ae0c2c17e82b509da1a0c27d8e6f093e0e5c7eb454d8a9a154c0b38dca8aa719bc299c6830d0a14cc94b454d8cde1a0c34282bd01aa1ca43a782e10a670d8c33986bc89eb015c17e830b1c26382433781e509ea0ad455781631c2a37b42c583e118f913d602b8e091c2613d40b28dec89eb015c34182bd00ce1e0470a84578b4619cc323444b83d60784718417382e600c433b86830a6600c21e9c67929dd0ef602b8e0d1b16087c73141d999ce309c3d68cd682e7397c018817307a60764182868506160ef42e082c90ce619921e9c1731c7a015c0ff8e7d1c4235c40f4830506160f4c1de8e0105924c521e9c0310d0a1a0c22586870d0a462c1e941d98d061a1422581d882e7015c7108e7d00620bf4185837902ce059415a8ddf053e115c6cd81731c0239f418286830d0a0c2c1648e3d057a305c60a8ad91815115e73e80571c420a7c70083050d061a1418580b1059238f415e8c17182a302c6e891671de5112e2af8b58880f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c1ae828087bf05ac0d283df1be60d7443b9173062a215448d895d0a1a3d8a42ac509125e3d8c46281a3277e3c348b280d10ec609d430c8f1710a90f7e44d888f064a0f7a44dc8b312362334286912e87bf11cc44783df10b6232a1efc509034a22e47e088fb1c8637cc1ef488f915e22e465c488b8f660e2a012c08d109e004c00d80250042060445d94a111de221449481a5032e223c72182cb1115223e0d2833b111737cc4854885909e0de445a46f19096213c37891651116221447793bf1155222e4a788b30a1a343a442c6f122ca183e1908db0811b0bf4046816701d6183c42581a11e8e3d440ee8f568c1f06844418895111202ec7a38f3b053e3d5a075c1a503424bda046c2fd01d6006c046884f0d06068c0d0888b1096065c79d8f4712ee226c4478883112a11cc78680d1113a0bd4199826b1112221414f860e913b45cc1a783391139222e463888a913b226c4478883112a229c18c85091f81222e17e8161119e222c441889501762272467c84b12ed231e075884f11870694a35484f832a213c497470b8e16244416588f691730d0419e88dc91531504352484f8322213c18d836b0ec244ec45448b783460684197824301d522a6940886c914705ac34188d490ef11cc4aa486990ea03648b4479b865a0de41b88e491c8e45ca15ac1a503420cc415a46a1834a37ca331c31b22f90bae161916505d64d0a113c2270cc61a82385c2d905a6237a350c5790c8d198e331822712f60bd454c81910e1650e44cc42278322198c11386590c761c2c328879b06621a844b588c3106e144c89648638ffa20f41738808909702dc05c88b28f371c2c18d81a503420ad44b38117134e21dc4b585131c4a05e2350d447133d198e35089990f36198a423c31b26911e6e3cd94ed067e218a3cdc99505a60b7416c88690f36086444f83630afe15e40d08281124d1e6e434884b115222e445588ad067a1e6c6c481910ec204d4423913b2335212e18d88c711d620340c889570bce212a434c869114622dc44488c78662259a45bc57f0af2068413b8926914722e445588ad1b12388c09a8847067e14dc43ed427127121a628c88f3121e20bc711912d109f0cfc43646a18cc626640c886530e1650e2331c99f0cc6511c113863b034a25e44d3896b0a6a0d042898485032221dc42786a105ea0cc416488c3026a06143889165276e20da350c3410cfe089c18d81a503420ad408b81790e0644ec3f887a1030e1164350484f934e25e4a4489128daf045c36b46638afe198a41dc1e11ab1209616587d9863a485c347434f82d60d3a385c33f0676213a307c33d1c85160612c909c87a714bc35043538a162f9a1a7c68506c245ca191c36d10761d8a18fc7690ebe0e2a17ec57f0af206844938675259103ae17e80eb12020bd40d281a1056a18d433a92c909363e3c4514221834241b498690d081d70bf41a7890f01d60bf41a8834f06aa0ce41e988d7044e22f44798289064619f42c1857f0af2081c3ae87ef0b024cb2075c2fd06a603ac1a88849108e212c103831f069e213c19c828906aa21f433f87fd032a21a438593be81d70bf41a8834f06aa0d4c00d81a10042088447d88c5122e237430788a7196603ac41e80d91f0e3e547d182bd1efe0a7c0b18f748c1f06840e781a920a5088617e834f06aa15fc332860f05fa0d4400d802106a603ac1a78013018a209411088ad0fb2203a412c01300420314455880d0fb3036479842218cfe0bf419c82890fb21c441108837100a18cc4be88248fb30bf41a783390fb208dc31988b68c1f0bf41a880210026009445488db118e20243078633119e04cc06280b712dd1f6648988c30fb223e24bec289063e19fc10387550e06530a45bc2fd06a20d541a988c51156211c45488b729861c0c89d82211009240617e860f86aa0d3c1e9c57f0cc90dde09a86e885fb24041bb82fd06f6183c34183d292030ddc17e890112fa19e41bd497d86ee0bf4341897b834a068415a812f16d5259e0d281a122a924061bb860f8c1e4b2444f460f8342397c70681e11c590dde0d181a506ee0cbc4804377917a259c1bb860f12f63d6c0d0821f20d925ee0098021018925de0d08f511db6077c7a3496783460694480c901062524ee0f190529207418478581df212d183e02c91730b0615e4307837721cd2406009801b0042031404648e9834606941968ef71a7e0c4a473c60b066a3bda46ac353065e45ca464c121111118362c1857903460684991860d0495215647d83df298a245a383c2cb06d9089e0ca8855044e1c1c49a8837032221dc19f946126d9218e0c8886c8e0f21540c8886d125e0cfc383485d86760cf44644855844e203447c81950322238c9a6884a8dd3069437444bd88ee1582113c19110da089c417428b8026008406281132645089e0c888e7044e0a2c255c33f062e33f2145c19503221acc40880130036008407680db0516044c063891b01723cca145c8110026008406288af016e3cca113c8e70342089c319885d032a214c16582d7109e210c32c8863097a215404c9462844f239c1138653032a12aa113c1950516239c3598683002600940d0802111d2089c08983350c66031c8b98133125e0b2c19f8967113202e40d2890112ba0b2409a94d0913335fc14f8d82844f23a40ca822707be3ebc319890287bf) (ReplayFast.packedGroup 6 0x15de00987e08447004c111455380261f0a138c01304e1056600981588a67004c3e044fb80264c7a251c0130f010dde009877686eb004c3ad437180261d3a1a7c0130e390a36009828c864f004c30d42fd80264fa20aac01302a90ad600985c68547004c2e142878026163213fc0130fad0996009857c844f004c2a94221802614ca014c0130051068616886628027088400982270342126c0ed857f0af2252212cc61d0e75088611380130441094618b8f62844f004c17e889e84370ccc32541a5860613dc35241a3984619ec88c83e51e55019677e90ab20ee077c78c402583ba430a010d1012156078483b401b8aee1f6c82f81e72129004e00980251331004e01080650036069400981a3105e24bc4cf886d06e209e43938703111d00860d2818f125d006e0d2801b069e0dd4497401b834a004c00d81a1004220bc497886d06f20dd413d82a3113e13dc07688b10946453c06d82651b79069603283630a9606940cb8df328720cec48740658b0615fc2bc932d00ca0de41134065916a0094128401384b20de400981951169004e009825904fa086c032879b04fe0a1c46e88a7039e245a143c90f057a49b40c7886c84ff0de4742889484b3009410d82270d8222d4497899911720c741b587610fe23df445c831d06d61da43af88991079089e0128227125d086e012821b04a3089c0ca892e8437160c2bf8579265a09441a78025062a019410d850d10ba0dac3b4875f06a60e2c41b421b843624ba128c1970437004c0d0837906e20dd413e82a309ee1a9444f88b109460994377406580260684032837504fa1ba41288165043622c444f406580ca230a128c5830afe18940328013004a0de41b8837504fa1ba4306879b04a205ac0c4917304fe3b5412c88d684a304d40b288b50342058415a825122e622c4308888884a3068427d80311d1237a4a5e8efd1192224210dc68506b645ca032c191002600940d2806506b60b24113865f032a058440889351196214c49182b5282a2ddc47140658b0615fc2bc8287004a089c497837906e20dd413f806510c5064e19e850d063e0daa009c0250b0615fc2bc8193050e0a041bc837106ea09fc4158837100a1ff4404867d064e0d2400982a3112a45cc41e8e4904a2096440783771631004e33e8805002606840108e271d0a03146d0896704362032415c1930af2160c2bf828705020de41b8837500ca09fe6e28dc722e5064e13f828102d6004c010837906e20dd40c99173018a20ac45d80b71b4509fe8f7889b031e09fa44dc18f10212266285838a912b0de41b8837512c1221e1af88a8804b0094417488586ba08f2441cdb11a111b1e08580610d8d21de14993a690b70d042978ce8817f02fc00448558d62528a011c0231eb11cde18b8736909f11b442d422d80ae08b23bdc3d70ef50afe1ee82be8f8b146c3e2471b834a1c6a425c32d29c50b8e0fb82e2905b165c558470b86021c2a219c4331059212630192309087015c6aa482380ae383210dc21f0435094612c8250851b1a0c146427184e2044a39bc33b22fd1c8611a8efa8e170c3c39046a1823622fa33cc54507bf0cbc191c6ab0a9a173a11fc6a9047d0a8e0d181a50d0a0d54189423d8d0608f2145c35f0625096e16582890545041e18d833f0a6224541b580f9227d03ae18d81212571019606e80db1091009642786830026006c012833500ca45cc0b593f111d20de4442827d04f2044c39b888710ee225442180b910d10196032837106e60a2c45b40658672009419a81a303420194125860b125e32e44aa408d86364ae2032c85506ba096c19c835901d611b40128335109e02c419193230c16239c03286330506370403d8099020e1bcc3b38c0301190c8e42786c3051503ae427890b04b626440c088ef12520c5c16583650ec21fc4075425b804a0cd4341825b06aa258c3558ca522e64c8c39b8da10172225212dc025066a0d3c42a402580260084062802481d74dcc4694065a3ea19e4361402584b6213c45a846d004a4ef4075825b06361434427801b034200847b188c5069e033c19988ab00ca3674077826705fa220c871849b29964af2032c135029201944564025804a0f7a12dc02507be0094075884f27e21a0c411884b22e60c54199825b0d4e0c8c1b5876322ca223a191c1a5067637cc38583231159096e07586a104b60d0419d8916911f4efc45e425b804a096c411484b90460094075833906c2096a411c84f0afe15e42c1932c8fd70d0441143df909e0f7a12dc25b0a5e208c13f46f186361faa1efc92904ff4ef4457425ba77a2312075c02510a9023649084c712310096341832f116e0dc41bc91730e6e009413d889e804b228c45b837106f21a0c19791730e6e00944428579002609fc046816702ca07dc04c80eb0dd20f7c12d866d0c664b8491084630de2212c4ac88ab12ae3c32425ce2f1baa39ec82d8e6c8de302dc45646119bce389c14f8e8484b703ac12d84f709fa15e432591bb1cb2230416380f91d7d0f7e12d81a11b1a35f444c8956811b228c12d947e804b1a0c2c18579011a00941bc832f06e245cc277861127490096427885507be0d3c425833306c20094046857f003606843788877020e040c06892050502093c23f91b91ebe3d548ac856d1ed52156427819687bf05ac012808d0d06068c0d283df0666)) (q (ReplayFast.packedGroup 6 0x204e3d89165255d1b8629886e110e9203e13390e28ffb1ff4542422f8a7208ba405c36b0ec244ec363d28115c1139627292e0844f089c3634805844e2102365c2270d951b4e11386d28017089c00547a7844e1e9a364c2270d911ffe92b816504011ff6a488baa8fef14ec06d84e28feb147423b87c08faf449c6e847d388061704955479b97ee14b431247599ec634c23a2c7b111310896a21874504491c762398cf2870f11b426f4107820e0e1a358c52f08ca10448fb80e30c3a1fda272c011091d0e0e7a6811287030d0418c8b4a86ff119430e8f1685f70ca47b141ab851e06aa177c27902e50a6e1ce93c2844f089c17784c307020a6c068837f10510a6e1c0822705de130c17d892506361f4c14d850d1b3a0524414890709ca0e2a1c0c8310fa60a6c40380d106ff089c1bf838107050bbe17789968d3f170443144e58d624cd2177c7d305360bbc1b0822706fe0e0490280d110620e0e236878c85df0bbc113886112e50bbe177863313350bbe113852d0cfa089c286838307020bba14dc29b10dd0bee272829b031e21e417d82270d3e194431988208d3f139414d818f10f20bec1138873105e130c29185c310c9139633e82fb0536089c28684e5031e194441788730912133442b852d101e1c7408b87b1297a2062272c4e505361ff2272c67d044e14341c183810a560bba17dc29b09ca202a177c7590fda41ea14dc2ef0cfa0a6c4cd42ef8536089c298850d07060e043ac87ed20f6266a14dc69f05de1224291829b0fa615140ad859d05f6153432d885285f7151417a82fb0d4a4f3c2be415b8a8a12242918683235218f417a82fb0afa056c352429b89ca26843eb833f0d3e0bbc3cd87f5100a44ec3b0829b266a197c3ff4805844e14343fa869f0a8a0cfc17784890a46448c09a937d100a0a6c3b1916502f2045c24f81cd02d1201632088f48fff190447047f58d4e265a3ebc69f05de148c3e985c312611f4e27289a08f37139418d83210f361aac32088fc8f37190447242ef8d3e201432882ef104d1a7e113869f05de20aa34fc633132e25cc261822685df089c286846d05dd1396113850d07060e0429793cd0fea1c443d885510fb61e6c3eb85230d3e1f4c113850d07060e04272870d279a1ec4409818f0c8221cc42684cd23c2215c08b940910b211543ff48138d3e1f4c409818f10e5204e3e9822709861ff60c788648faf1f4c3fe818f044e14bc2868383070219fc3ac87ed20f621e23cdc69f0fa6089c297850d07060e049e687b10aa21c443fa818f0fb620ba34fc7d3031e1f5c1c18381044e4f343fa852f1c7e1a7c41083470f351f5e113852f0a1a0e0c1c0867f0eb21fb4319881320f620d443c834d0fad20d60c787d28faf089c286852f07060e049e687b10aa219fc3eb88389027089c1c183810a5e4f343fa82e50d3d1f4e113850d07060e049e687b10fa60e2c40947d3844e0e0c1c093cd0ec61f4a413c227104e132441a44e5844e14341c183810cfe14bc2724863a3720f1403a8d9c90c312ec4b2485f8caa0882407c3830702203a42ec6050bfe0d3a429c6850d4a069417a828d0a0621462f691a885870a2416782c2907f1b14013418d81261a34047802882ab151c0aa818c84b7458412d483d8d461532417c82f10bd20de6ce877700ea02b41b880ee905f1324439482b905212ec413482190ca12ec42f481990f62162113c2271305201e1b092048f4714b422f43df8a460f7a177c38306fe0e0440380db0a760bbc3d147dba746114ca664227844e1f6a408c4130441203e0d785192025202e0c7887e844f089c4058819044e202c0c8815310ad202e0c8886f101620c2406c2b500520e9424f480b88d60cfc40348098b824972403c0db10110e9e2d183a68fc30c0c17d823e8f870d7c11f479b8cb221423c7d17705b22fb23c0c3a12795089e0c8822710dd1bbe1cc86ee88bb0b4c37a42278f361ff422e87810f1e118c23b8805044e247429d80db10120bbc3e1478f8f361ff422e87170fc11e064098227107d11763cd837f0702201438b86a908c611dc40680db104214ec3c0880b06be221c11f8619066a11744038cfb0f1d203619f880986fe0e0429d91c3030d20164d087fda9ae20c23e1c3830702145c3d0870328ce24c2212d33108491e6e3cd87c30fb512f628e84bc8fc3065449e47db832a24c23cdc53b0f351f5e1c1838109ca1c64386818701f205ea3e1c51907060e0433e853b09ca1b7c43047a39e061e8a3e0c5410d5a15823cdc195107224dc18d91f88f230d6c11f47818a76038c1bf838108c6117c3c9871923ed1dde2a3937c8ed3037406d8a9a839b17040e6475b86e206323abc18114511d3e2328a4683c7440479681e32185137e33184df0f211cee22a8727a34a183a38ec38107061d5a377c521283641ec08b87ed13262512374c5ff04411a8613b8e0e8cf70c74285917b1ef919e62a8852f0a622bd42648adc8cc70d2c236861d1e81189619e91fc88ab142422a4013865e1494009461b9e26078c8504611a4fa18ec99e460d841609d22e3c2ff22e90b8e33a82e2864716e4994401380260c8a1efc01307bd170e00986788b1b004c3504583802622022bfc01310cd15f600988be8a9b004c2a64579802621c211fc013047d0df6009837c803b004c00e4073802601ca0ebc01303ad) (q (ReplayFast.packedGroup 6 0x52f41e8cf7d18610da6286838b0f6245943dc86df06360da47b183d086d33bcc62441d983b214341b48a23140211a429685510f6223348b294c3144e1f9419086330d1e28ba1b4c1d905f20da2454c46914050da62a5909103b222a41b489b3099a26ea1b4c1d91152052c1b48a4e90e3201c3978871144122a60ec850d141622ec319852d0aa21ec43dc91650dbe530c38388a89177143429685510f621ee436f87070cb222ce71d8a1e9153196450a44df9556137c54848a79576530c55141d98a9607640cb473191da2aea2fdc6550aa50f4662694c31a4907661e8814b03b20da63bb84890b82228445841d987a22acc2a583d103b20da436181130e6217ec1ae88a124091cc619a84e90e6246a2450c14b0a8e202425c436987a207641b48806901f166c2ee47ad8a1e0db21b4c3350296151c0b5865b0cbe497442984b9091a0a5432585a50516493400c8af283b311b42a5850d06d222cc28687f903b10da624086c50296201c32f865b019e22f42a384b909d2203c31392d112a60da42ba92e122410da64a9836907524aea1e8c46d0a9612043d688a10ca2052c3bb865511764974a2c83d08f5b11b445387ad0ca2230446288a8918319cc08948a9a17222a426f8bd68f5b14343d68651118214bc2a887b1098e1f9446148a7918e1944236867302262314453488584162212462c14b0a8e05ac105835d240a08f44628659197612e2462c65524b9229e28688a71189231e2a584810296231c2a388d10972195442384e909f2110422380c3229923460a588d1003201c40b448c78a1a152c24085470ca21b040a588c706ba481407488d10972123421588d303b22356297838b1f364e5a469d311008e4aea468c6552391231e2a586c108da14341e888a7898e231c12888a6919f438c7d380fb1e25233651684cd1445232e02592428243183c8f08121192d2326650860f1841231e6148b97178117ee28689cb0bf623163fc88a88bf711d445943698a1e0c6c5e483690ec645943f285fb1996183c61248c3a0f632aa3d6cc8b18321eb464948c1995a30843d68cc2917322e452948bf8742102245ec0cf26aa201a45dc67522320f841f6910b039a3caa450c651114122e650787ad14d122de51c84c7149922d65058a4d0f5a2982459cab3099a131c61a82511a4522c640388af8e5e1992456c2f50602092412581b9050510e621c850291570a0c87148a9992a2f945cb8ccc914f33bc6568b9717e91d0e3a180c10051228e99e93910495227e2328a428c4b0c5c312489d81024b4410782489137447c2a8428b8d0a082c14547d985a61f6244cd4430af922562988abe91231da47d248598cb6214c15188592885223e04086a4911306ec110488188e6326a1bfc37f13ed21ce44084c910e5220617389f290ff28742648a1490f329142648a4090e70b9c4fc4871943a2bac4ff486f8b0605a2436ca670992294a433c5f3044121964db84c9137521661839084908f182430182208e871d0c0144841841609dc12148199032078a3cdcbef0eb7132460243d18c520f4488e43d980ae49e215fd3b1057e0f6488145d18ba21754110442b86ba1d6a114c42b04522c1a07bcf2b1f7e03dc7b84759a79e21223a1c58525b117be0a785ee8e63181c325471d852608f22f7c145005104fe52a854b001620bc089871d046e04fc13c92b082e70c84382413f81ae152c0058a55105e044c38e847f0f35035e0c78236801720bc11b86b71a4e002c417823714aa1aac286818f174e34c457080d3a9a64eda005c82f046e1aac35b8a5506e60de4005820b02e6063c0698c3715be34ac190874324921c0c63a860f1932306c67840d382e6082c35586b701a6035c60d8f9312a1035e2868ae50e3a15443d787b122ca035c72a8aa50e762b2a06bccf50c1e30ea069cae11a6230e42f78c76801708dc41786b50d561adc52a818f1a4e2b94420850d0cce2b8415b87310a1a1ebc3d8913b22ca1d6443a80d701a623445fd8bc329a24784085813f023a002a398c7310aa1210669386411a5a1324686482185da4dfa3cdca55104203c47df475990ea53345fd471d8e3a349a398c46d1a4d1b1e06d8940846f2954658823715c20cfc42386c685d70b641758e32846f064411b44e38c620c9a22ac0dd09c50a768d28454846f1d6469342078e620c5c19e8207053a08da3acca550f3632c4236850d06361d623cdca550f3632c44328859108121960838ae090b3082c41783350a1a0d7c3418a5502d62194189838b0f624594a338cf30c1614341058ef9224a02c408b9171049609dc2d282a924fa192c42c93b290cb1a9c318886386ee033a430c5a504951e6e52a846d19620c6c286879a90b3516ca5e46cb800e1b2a327c6a70c9e15e2005d2710015215e1a0850d2259214e3038601044121367a188928427084c71f4839864205ea417c31d1a5d1e3e8b287b107150c763c781950639202e00b923e863b1e3c52a819119620c74570833f10151e3e41c882f0f1e511c695478f94aa060461b878f287234a419d865318e921069de8ba69073295441ac50b106311241c5482f9962349c52a846d031e20bc2988ae0905f142c2e4482b865252523a2cf010e89204e409887a8e1f0e2c38791e28f7f142c2a891a10f7d20a623a93ba904f236443a482181b62a5a40cc1ef1e11) (ReplayFast.packedGroup 6 0x19442bbc6350d811266274919088bf04bca5f437f86760cf44f5436990ca21cc43641c3882e0f020c5c20f044100ae2a5819703160d74082820b0662052c66485470856070401580c31532092c42386090c0612641b4865b10be0dfc527418b86d200ac22f854b020a12640cb86291092159c527858d06fe198442386610c5221246648577031631040e1437f8a1a1994436837f10fe1fe416882d308c6274c04c80848aef052c2bb809100f116361b4854b020a00ac24c845f0c5221242b38a4f032e17041dc8847038733241988577249a070c1104577a40a1d0c06188ac8acf18e442f446f8c52212222fc54b020a00ac0cb84990ca2196c237811308be15da237c6c50d462124151402b8a96065c0a581051992151c0158489025e12e42e0846f06ba10ac902800f10de4972237c02b08de0da4286889f0ff2298a237c54b020a065c403814b0a8e122425c85c10c760cc44a980152486033c313828311390dfe43685671ef90aa6508846f142505fe2328a48810b17042dc840a805716342a5836908fe0aa444f854b032e04140a58cc90a8e10ac095802b02fe0da4250837f200e412c527810b078e0254795805b0dfe02121bfc1050a96065c0a58cc90a8e10ac095835d240a082c36286c306fe1ece04a816886ff228427c86a30cb6214c2f982a2855316342a583690a1a041400a887905520dfc43642a9913e152c0cb814b0cbe505c43f4015832e4fc4198924f0d8a1b0c9da88070cb6214c4a992430c7e216400a82a9213516362a581050ca2065c0a58cc90a8e0da4250858d04160d74215920508fe227c0e0812b0012318c31a8baf0d82099c87f904b200e447485f81dd1641163632883690a1a290c1bf8a6282431a8c09044998a4212242c6819686d30da424c878d8a96065c0828521091216360b585470eb21224097814b237601cc3bb4577900e033c36889530aed12662a5849906d216340cb81050a9611b4320875b86ba11fc6d5941d0a8e122424882190d8a052c902842b114207041d08095078e0024885896d1d2d16362a5819709320da4082854b0b1a1b0c236847f02961ddc398c8ab0c4f4f5c303c09926c916361b481050c8216322fbc6010c0e15f22c6c54b100e126408283310d8a033c32d895325a2189c921820f22a6227224cc3690c7604121b4c54b032e11b4286838b0f661bcc1b481d902090da62c6831b0a1a0e2c3dc86df114a1ec48b294670a960da43618be902261d6c2fb43698b1a0c6c286838b0f721b7c3d89165224a045c77c80b128ce04142a5865f09320da430588a506d60cec5e9909b100606dc582436986d24cd4632458d8a1a0e2c3dc86df06361964328858c8bef2fcc33d8bf48b1b2f541b544998d8a033c040845f8aea19121b4c8a517d509c631f83d083b30d74664814b240a0dc4068812b292605a2090c8490af904160828a2b0a96065c0ec8369091204142a581210a4609c41c1845f0f62459489281172796052c24c83f302d1117e296850d10f6290a090c12106d21224082850d03b2163439887af0f621ee48d991650dbe44943838871022e0344a5f84990762117c2fb8a4688bf14b4208846508bd1cc6296887b14c217de18b88bb148a0b6441294eb14260d0432f8a488b1b04840ec8369020a143432c858d0f621ee436f870711651636530852d10f622ec52142718d060da4244816b0a8e148c281840f020a201c0688499076209c444f878c86d304149e9810502422934a6191650ec61c1c32c8a1a8243282c082c1d906d2163408281210a1a0e2c3d787b12276459430791e1022e52fc55c88ed23c6328432f8c508543045ca5f412183b20414244858d06d205ac2a3846d0a5a14341c587af0f621fc48b287e50c1e478408b94bf09320ec42e0812122ee327c34185230a06103c3c680d11161048632c865118a24dac46441058b1a0da4082850d07161ebc3d8913b22ca530c453873123c632b432f8c52820b16341b481d9078e152c23687bd0a1a0c841c587b10f66459439f87e50de64784a61812102f6047408c8ca9123e02c4059917719560cd430585f7100e034432f8c5305120b3c15081a72102076c08247bd86d21634286832107161ec48b287e529860484460868f19551e8e06887a30eed041636581048b1b0da460e44798a1a14b46d880b908223bbc17484790f790da6236836887a30ddc2c6436986d20764286838b0f5e1ec43dc87f122ca1b7ca339125022e2144a5f83d1117a20047be8d06917b14341c587b90dbe0da43d787f10f624594a33885103b2449408b94bf07a21c1c32f880118cd0f466178893181e197c1e848518a1a0e2c3d8916528ce1ee436f83690a9622f4a6188c310a217dc6778aeb19d921468b294c30fca1434462885122ee3492462d165298638ec69048c38a1a0e2c3dc86df0e0e1ec48b294c30cbe200463748bd86d231142648c3290a314bc6fb8aea851b214414647a387621e8a1b4c46d06d122ee7c794be86d30da40ec850d117618cc1c587b10f72459436f865928ce530c38388c118c122ee286838b0f621ee48b286df28ce44943838117117652fc32c8e3b18d122ee286838b0f6245943dc86df0e0e530c32882510cb231ca1b4c50d07161ec48b2946706d2230461643698a1a0e2c3d89165224a045ca3387af0fe2076432883690912)))) (q (q (ReplayFast.packedGroup 6 0x24404a84b9091a1d0a037c50d00de52fc093812d02c212d43a1406f831e118c03784c9167908a624487de821f1ef408741af8b2a481a08ac307022a1612063c46d018d051600a94810a4e043a063c0c70dc229da087c01508da063c2fb8890818f2c344768a6a80df2c2c3708a78803f0054a40801f01321dca021c0470086127a024c06f00e24df200fc10f017e152c00f8049009b197c35d866108de0992024c10f003e005405f854b09120dcc13e832d00922c1c7528481073252f41559443009a09941db85d3081101367528b070d7615141148201036e20b2024c27d018603042f78169056a01e41dc8866803f043c00a80bf0a96007c13e804d0cbe1aec23f852304fa197c5838151009218a425a8169024e031c2c280a9010a022e42985f304c90136330880e809312240268049093d007e0878015017e152c0a285eb06e609f4196847f160e49040d786830d56080c04581f9003e08340db937a8407148c244849f0406102c2e9866484074b5c10041af840207e42ec81a3836e191a0a2c01504fa02fc2a58483075a2c1a087c4df028a043c0a880930345043e0a284df002a043c32f86291092198411085d9040505160a28099021d051626f801504fa02fc087814502d2045c0d786ab0c5221249e290110ba60a8a0d7c015031e02fc286838b0f5e1ec489d91650a1a05e40d782e525022b6a2f5c27d0bd5051613e814f028a07e40dc8742821f043c293c54b0901137e966810e840706ec10144af836e20821d6c03104fa203c2dc837304fa0cb49ec820320224904063822b003e4dea0d1c08f10c9043e00a837304fa02fc19681a3075a12bc06180c1013217bc08784b5877201e2087c4b50132030406185ef02d21d0c08782c8896b026406080c30bde05a425a83b9080a0214923884904fd12d6061874303f2015c1158722895f068c00a827d01322c1a1d6c1a3013211b40d1801504fa152c58380b1075a063c286838b0f5e1ec489d916502f605dc1728321022e05a409a84af096a07e45e7872900ae149c35584df0a6206121d6c405081601342ec83ae82af055c43b41a3802a09f405f81a3075a21c4020808f02ca059c3a1848d19924e9c1499365097215149e24871865a4d94049808f02ca059c3a1848d274e12e418384e709e6228c22143ad960e02c406180c10a1a17bc1c581690f62045ca0041a3802a09f405f832d0a9621c40d183ad008209f419682f3041a02a432f86610d7618a442992450be622221d6c54b0cbe198435d8853048e09240dd818a834721c40478871006200541b9827d017e0cb40d1804105e6490400f820d02ce0c4c14a81b7104223fca1241a3802a21c4236827d0942068c0c7816502ce40cc2d481db0759068e00a827d1d4a02fc4388373065a21e40b28167253e091c12481b703760c1c2c281a3022921e60dc93d92516091a438c015017e09f440785b90401219e40785bb040121960b388770e85203e100880f03f11c8613e832d02a205a4024808b248a007c0db81328d2f08040fc859b2431149e29380c72482409205fc015065a19cca7180be8cc717844658244817f005405f86730e420cb41bd83010ca218a432a86310af213ac34b88668c9b036c06e8aa082ab007c00886d102a902fe00a8721031e02fc31d88790f1a1e1c33a8c550936025497d40bf802a1c84339832d031e03c4328862906f60c1418182ff10f219343c380bf10921744331849a817f152c236847f0a4e21c40b28167012a02449d38029017e0fe44b840bf817e21940e1866290f311b42a584810e4221ce33990e290e33ba4864464d8bb6509432685a503f52196201802508151c86328862910ca21242fd80150ca218a42b3827d0ce6152c3c38865109221bc39085d109011c8633986510c52212443785d108da1c8485f898d21fd21be42f85a5004121962b380f10ce621662a5847f08da21463b48fbe903313f40d14025808e4392010c021004a07940f5905e83c7078c40c8f1903ce42aa2a9c8490aa500960129094904b01b410047bd81e2159e0c78014887319dc62a430f8ace2a6a114c243048e0c3c11484388f0f11b43c3478d8bb648ca3c3c50d14ee1b845844773802a063c13e854b090211b444843ad8ed23eac7bc83ad1f391d6e2868731a4ee1542391c16d0e45198e2d2885e8bef0de400a4567870e2bc20d1ccbb28860882082c47317d1040e42f8295288500ae1f683e11e3900560158a2b02061e342a581970056220400a8105020619042a5854708fe18ec0a5875b0e624df2081c02b02060762066c1a31e56442c2ee85bb0199076665e84c9194d040e0158a2b03b2106c0818015020a0a5c10c854b032e0d746648577240a07040958c63012a011c240846d2216401c00484970ee50766081802b020a152c2868881032e198c0ec447981c62252081c1050206194431488490acd040e0158a2b0056194423c8cc0802b00ac5158015020515de2a3814b0855040e2a586c30aee041200ac651002a152c362810504e2143401588810d0a0d7ca0e820b0662152c0cb88070bee03441b88f37038209dc84080b10206198e379888a88f311b4286852f0aa21ebc3d891650f0e198c5ed847917b11bfe1ce8cd08b1b036c06e8a92802b152c082858d0d861b1400a863f024100562a5858d002a04122c6c1050a96) (ReplayFast.packedGroup 6 0x53b2082c10513e1131e2858690896f084401444b5a27a5422259c76913ed128e7498b7e82b305642154483a5aa091223cc2e51b6111be74989e08103530404040bf88ca02fa163c211058d0d66147835902d60cc4a2184a288733a4c4ed43e5986618cc62243df9cfe2ada1ecc7a31b390da61b48a4886e7290c9db8b9886d34ef45ce43438b3a056a18cc319062e2762186c4730f7d0b1e1ab9236855b11cc4fb427d8c3a11a47a04273a1c216047d240bd817202f44f442438a461e02120c52d0481031e32680c68483142443d423d88da0be2116c46d113d080e15683d8840316548c3413f802a04fa0fdc20b0d41062e33a88fe828b0cfca144115867a0cfc54d410988ca326a081ce93171502fe1a4847881770cf4a51406f81764e12025c4171675010e1908c1e803f0f942594015802a0cb4021827906a20dec00a804306a209e4105832d0a96063c177801f02a21984286804b0a5a19641a191ed0cbe1aec30a8c1b0bc225443da837d104a02c4311832327f6192c2f88169253a045c23187308097010c00a801f0cc209e4177835104160cb42a581090cb21aec42985e100de091413686a100964a1a00fc043003e005405f810306a209e4105924704d9040e177818f0d6a0d0c2b888b50912040c0b784f7231e043e2f780750971040e0c7834323da0bbc1a8832d021e1824081410f86a2082c196895b26f502fe00a804305de063c1a8827904160cb41a1806f23da202c18680bf0485042600a804306a209e410586a304d9031e4fe80e3137d022e07189f8809b47dc4fc4043802a063c026801f018e042402189d1022a022c00f810f297e059c9a38064821f152c2f182f90902446485f81e521fd010e00a854b031e403408480c70912013400f832d022a1aec29189d10c82043c0b380430d264bec922849b297e178a08ac015031e042431480c7003e05140454109818e00540c7804d003e0cb434286510a8a0d5408486a501e202042ba820f0be24b8c1bd81150332008402480450466172c0e580af0fa1045607889c313a626ac07182c682130054328801f018e15141ef804d06aa1a14244818f065a152c80692bf13a2126c62a804502ca059c02481150b960c4c2d2921c818f007c00a818f03160da4084801f002a063c0c5804d13a2031c43785d1116d068e30d90d08317042400a832d06aa01342a286a5010215d4107837b0ca24b8c2f8818f01e2007c4e88199004208cc0228a4f015e072c0a7ccc90b05042600f8015031e04242a5900d06d2007c00a818f01e2013435a808b13a222dc21c8091012a062a084c01f009a00542a5818f201a1944355814f149e05c4048809501e204240c5c743199222d2084c01f002a063c296850d113e15443d7913b021105c695f8c54829f274c26489cc828b19542a94121808e0eba087c54b0d7600541bc8c550c7a4b8a084c9f723ee26e2026c0152902005413e804d003e32941aa86290df627da063c46f011726e44fb8a630d62290a026c0152902007c04580c70e5e152c32f8659009a0da2063c0c70132022c063801504fa543c0fc82010376174c0908664818f0054045810f018e007c17c818f216a14342a88a39099a1ec43f2907b14c21ad452f40c78cb6194413e832d018e07ec2ee86090f6e09141838144818f06ec090408b8116026400f8a39021219642668a5e8117005413e81090a9607e410081bb0646543c32f86290d7609f410085d303f206e40dd832d018e08ac12087211b52022a063c18b018d04260a78099029e005413e801f065a28e49b2816502ce024c04784c7149a122415c811520e60424122414f821e005413e82010ba607e40db81b90376543c2a5847f065a0dcc40c81a3080a4d140a786bb00a2080a0a7c545097215f40a78171022222620d1c01504fa07e408783732a1e007c2a5847f0ace0ee413981a30d760da410182b5041a0aac11e41a384fa07e41dc827306e606ec19684b702d215f49ad9442821f005413e820103f206ec19140bf852a08b200fc015003e212c241801f021e044c05f81a30ace03c404a80910e8633240b394bf0c91068e00a81a3003e02fc25a819983c6066403244b5831e1e1a241c01508da152c240801f031e03c442841a3803e043c05f80150906063c07881a2887720b420441a384fa026408985fd119e10ec94481bb0345120e00a832d04fa007c087818f01e20dec17f83010e920514078854b0902233a0a2c16502ce023c9d38742821f005400f818f01e2216202cc0dd01b62a7200fc015003e175c2a58015017e007c02c834305de063c13c820b065a1a8c35d86151836178412285a50e9202c406085ef247e192c047807509121a5c25c8af307321014294811708c61d6a02cc015003e02fc2a580590cc2120c03788530cbe1aea02cc015003e120c087827900b20bbc0c78351041602fc2a586bb028a08f2241c01f06860052087c015003e09e402c82ef031e0cb4145810f028b47b414a410f802a007c35191fa80df09e4105832d0cc5016602c8ea50bea419a00fc10f028a007c05f80150a9601bc0c780f106f211fc24183f702ce059404880950e86123466484b9022a151460d86ba89070de42528c54875b1a143d2406f802a520403740c790a60922037c01f002a063c2868145021e02fc2a5847f018e151403783f702ca)) (q (ReplayFast.packedGroup 6 0xd042868a57225a2e8a21cc43914491d9657d8af911262bfa361cb8309922e1a2ffc313042214cc0b4426d84da199a03cc16700f20492136c54702963324215812b150e063c142854b0d8609b411692b084db0a142a38cc9029610ac095854b0d860ccc8fa85ff05461d941ae85bd04d91d9618394c902d10c9608b83248d23196c1af86a30d21127624e87a90ef61d92226c44d06e11f7e31c867310c51f4682584a922211efe274938e896f12dc135470b8c861c2a3dec1e325a60192192c3250a1a05e23dad1650a1a15123d1c7b122ca1ebc3f8850d276e37445be8e7f177d1cfe183872386ee09b2390c9c71cfe275a36dc35d02d64b2c151468b9c7627548b293bf1c762c022a2cdd11a1e279a292c32b233904c610892d881b3122409840bf94c64ef45dc404d8a4a1aac42e93a4802704fc0c9831d00262b84417863514aa03643208d0c80270c740098509017e0132232c41b054e45943f28e931b2e279a026c73f00260c740c9801508ca01344dc8a890fce2bba232c9b9151211cc36d93ba809b0054355841b0196152c232847f20463dc2009c68b063a004c2868015148614c484f871122ca0dca009c31d0e7e1a2c009804d002a0d2429880e3030e1c44a0291650e464efc5db404d8e7e1a2c18e8013002a18d4320804c81b314c484f8711099245949df8bb4809b01342648720809b297c6a18ecf1769004e18e81930a8a004c3288685002a152c078804d091204bc22f86430f4646ec11e84810af6104c8f985dd1b7639d475a80d90cde022a026c7b5009a29343dbd3bd17410136a0284c910ea01323dacd41099234723d1c6430af91a2e39f831d03261a2c31a80150ca22bbc3da852d0f464ef44df834b19d11ed630e8af08d171a2c34d80150f691a2e00a868b136a213c541468b95e2151400987b70f7a143411e868a8f7b117c30447b7802a26f49de8a8c8f6b1e8c3d2d3bd13711e8e4d68387151d1e6e864837921fd1e1e28480be8eef0054517851513b51c8e1738a688e430b9c68f46db8a5e2bc2251c4a31911182657684c915ad0c765e3830d861a064c18e8609181251dc36d460998121b6c297850b0c121722156c46d277504161568104863b0c340c9831d0e422a6c4fb8653027e2f44285852b23ae44ec3d7846d0aa11c8618686db8c6a301a18ec30d0326194436d831d0a561c8c390940523ad1c8e53e89af0c124eea36dc6510db61ddc3918787180e18cc3298bca8f0f14348eb871122ca18d44fd93b716bd1dde32884bb0e4718d45fc46db8c6a2a7a23ac12b02d10d4e25d8bee861b1b6c0c98723153a27e41a98bf1061a2d7409f85310a161124260855117c6118c23986ef17d50c364fc8531061a4eec5f5846308ea1bbc5f1435386a61dce25d813e8e471c8c36d877316b61a2428a84cd0eee1e06261882e8eef2fa422f8be08ee713245f7446988d215423adc75f04811d2619f94388a4f018429381788e7f064c8f846db980e19043cd460988da26ba0c9c6090326063c5ef435386a627e2304c6090326063c60e42258d0a05ac934820f044918260c781931456182411b84c30db618d465e46db8c1208dc295846d0a1a15443d88e3b197d182600a818f1456213c5c240818a921a140b580cf0c120202338cc8d0986130464844ff810a19aa226c1891a8d085e27f821687a711341e946098ce2392a1acc5250c161822106c20d25b1064e1ac819313ed0d660c983590db604fc398c4c318091ca69dc94668db74ef45ad4353a77a2d720c9c35306b231140c9850d0db61c8c4ec46db863614b419e83630db602348fe8a05022e130c26488a9046e52fc503435383260d4c1ac8a5f0992190452646279742215c68f435386b2064c1a944558296189c3bb435388aa0cf41a9445594ca11544f38723898604fa22ac33d06c624140468a47098613342648117046e28f4a5f8a5086b30d64394872306b2115431a8bc688ab04fc31a852b06360e1c62486a7019e044c30c845518591c8e39183590e5318d4505472386b2064c1b18723046e12ec3198bee8e471434328865916b62f5489646b1863e22921acc6b1178e1c8c1ac8c0717a20cec1a9472393ee301c5ad850b225a0d0419d8c090e43194c5e8471d89762932370c6ef147d1b3619e846d23fd1ac60c9833d06a629820c9c31b03251a86286838a8d2f0e2c51046918e1609b233bc5211019198e0f38f84858304e416091da8cab0a240e791d702720b021d1c44523d60e8c4084011802200340af464f819e19dc3624567866e0c4a015c64f0056159a327c3db07ce0fa478f44ef9e520f5479141a589de20f40d2464d86020c1c16446318cce19942e087768c370bdc4a346158526049c9c343d18c7a0f422fbc85d0bed14a629482648c130ccc31a894a8bef46042f5c63d069d081e8b28d0f02ea1384103419f86c6067a2e9c61f04c9139e292883d02360d3a193c631064e0ddc08d8220864f15ec193419f89ce067c61f44838e7e1b341028482896b12d48fb44e38d4e138a273c98b05b22d22241c33509050496092812b0051138e32784e72756187c271419f85ba2c3a0cec19d033e1d520e0c1c1005108fe199823e8b973d0c57545818a2e3be22b8c55f21f5159e88483e31e51154e10583570e3912763d4849c8a5310342dd84048a4f042c40244df85b2) (q (ReplayFast.packedGroup 6 0x94c298850d22ae1fb43af855104db118c116825f8dde08f2129c9bd1376145426689b508be26ca02ac24d03c6040c28680f7004213042618a65137628b451d851500aa291450e86ef0272118c2ac424d83c6040c28689e713ca0ca426184cd105e277422f868f13be1d6c3f641e382064f4a0d0c4c9149904862a58121105d040e9de81a10206015428688310e1e2df20d2c50d0e1e2dea0d0c0210a1a20c4546417182e2040c02a93bd0a1a0576387815c833312ec2618ba282bb2dd42648b7a80ab0cac0ae805482e30084304415f80422a220aec28f299d04a62a582370243130c52b40f786c6040a051c46d01b6225202ac0550a9600840cb92bf049a315202ac1290d06152c01091dd00aa028c097807901ee143412986790f5e44ec3f88e3f0241028e094805502d200840518641026a03dc28682530cf215643d78b1d2276534207bca73099229e2051c1690a964774147814d0c823e340a88e65257e028c07b41298252152c02a86bb094a078a094c0550042336c0d040f788122ca203cc28f029a04c409240558042152c8ee826d0252065c3a686ab02ba04ac0b087bd04a6015413893a1019611fc93f80f7282e271a02ac16106be1aac0d2868529820a8c02a85c10422097c03c415d8252152c010826d032e1aac8ee874d02d2066495f825302ba09c423f8b4f223219bc3cd415d86be004496194b106ee0c1c148829b02bd04a6094812b025e040c0ae817106f21ef20b8c129025e05c40ae42a98976130c68d415d84a62cf426482a8825305a4081826d0a9600848ee835f057206640ae8129058e0abc2cb8c54858f00440af94b115e64a6a0ccc3790331057608182b90a9600848ee835f02ba315215cc54b0042477412982a909922cf4261882f0c860abc1bc93a10c3e15f2157c35f0d220dea154c52d13a64eec57f429b95e609d2136c54b00424774342828f029a04c4092949d04da0ddc0cb85cf09ee1a62136c54b00420a3c0a691dd0d0a04c4092949d0cbe20bc29591f1257e03b40d082a9049b0de40f141a18a1a094c345907482bb165c39f894c826305bc163412194f62c748f189d68207152c0cb802180421f7c01081031dca063c2a5945501ce0484092815d0132024c098829b046e130c260826c82bb0ccc1ae94c9050a18fc39f41218a96063c01081031dca039c09281210296197c09887b301260104023804526ca228415c818b0a1a19142ce945b08f60a1424d86c511a60682090c10301ce0484711809325860a6c3224121831e00840818ee501ce049423792c326c20bb43348285269d040e010818f049a0484081815d055e367419992c329820efc8a3814702820d740b5853309f6084441943bf866616e438d86da855f0a1431f82a986ee09ba136c4bb19a50936010818f0206152c0908239a5860ddc70f41a1962a2cbc59687d9163d057607380e9024a318a090c28f029205346ce8c6301ce0492010c46f00410156158824c8043063c136805502ba008404c80930262199c04783bf046e152c23d86390c76048456192bb097611520aec02104da05743f3863b055e250c0ff415d8cce040e0a584750261008602a84f10342063c31d863902ba00949b0844d0472250c11b80211392040a11cc50d128614b411b87d30042118c11c855082bb063c1368055019611340ae41038976040a0d0c66d04da063c1ae854b0942052c902813101d204ac63187b3008e011423d86730a8a04244e4846d055206843a74545a21600248038593232a234c1f091d122310576309815c89e313c4098866689e309b41ae812b0cce052c90287b311421224a52415d8a9608b423f82852236057415342398f6245943d787f10e424efc5818e7f15f1015602a826d031e18ec11c87e7046e130425d84550132176c0ff82af837a0d740b58057055e471c15985fe847309b402a863b0a1a063c2a58239046e12ec278838b0f5e1ec43f887e520f631c473f8d2489e329445298ad9144d115666a8a35290e2e32226c54b031e09b4360423986ba052c902813102561ecc0b488a12552011c27484f9034712042214131999215da02ac1a304da063c11c82370a5a13c4a16812f0a1a0154226829b0262154423182fb04790a6ea1685330052023c9eb4131826202c422a405584da1434097852d031e08dc0068093074a015405884550aa2118c14d823c88ab143422a44f184da068c11c818f0ef512de0de86fe88ab1ec48b287a30a8908e622a94a4834709b40c781a308c608e4a16812f0f520bec11b84c30982153c3388ce515b2338a17dc399297a45e4278905d2786059404a842a847309b4a5241a3831e09b411c87a9025e50b411b852d0eca152c35f8285098613040d1850d0ce2338c17d8ce483470d74a5e84f1034610ac1b88147096d1d9628687650aa11ea6a1680d90aed08e60c782390ef5068e04a81a28473063c136854b0d7e0d740a592051992039c0748577024a0a142a587b3047109b6136846f851e052492b41038a5614342a887b122ca040c237426d8c6a09b2313c627194d11be2378a40820714ac28685510f5e1ec43dc87f122ca1b7c3d48e7f167e386c08147e786ba151c0a59205199210ac095809318c5040e0818ca08f533184a338c528ecb1ee436f87b122ca1ebc3f88721277e1d923bdc2370a9634444c484c30976) (ReplayFast.packedGroup 6 0x39c15a869f0c661524a60815f297a122c132842b0b0616e445f41e38042035c34f80d30c661434295814929824b0c12181930aa21ee436f81e2848705040a386330a420d842a4868502d606240b2822302be16e445f84fa819b033419182be83c7078c05dc8010175078e2618a2c83b3004c18c837f23f902fe2908503082a19da010c18f055602fc0f1802108da143429785510ff21ec48b293bb03b1008615581e3017e00843a7867b021100861558021046e078c05f850d0ff21ddc51241e381a6008411b84890a8e052c25c85c1055602fc0f188af0a8e052c0b584890972148c34183c10b82228403a80ad056a090c33286150051078e2868659045a4a3c0f142ab831e034c01082ab0026152c11b814b02521cbc318412982520ab42448547029612e403a80ef082a0294a7c81d0825312242a3814b09720d7490288a100ea039c09442ad8912151c0a584b90b8205ac3418e4b08260992155c0d7053714840b585470296122425c85fb0d0e104c1e0429193d211cc5ce40f78a1a004c4f48b9d16e202f63938550811b154426084630dc10086010822d0a56063c046850d277615443d89165017a03dca338b9881ef004c5c0873b16c102f607b860f06d102360c78021045a14ac28685510f62459421c831b1df23d8c05e8a48804314ac0c78021017e1fac9de8b848043063c0108a6313ee28ac1c089e28043034c2958021031e078c0a486150a1a12845318a2b06823ec40468463047a045c17d41a38a42003c006812d074a19dc0b484f9008202540d142518b8238720f1ca1b277a2de20dec50d067644b413d4021831e14ac0de802108da14349dd85510f721b7c3838b84804306f405f8021145506f6286801301ee0d1c70881a188da282a0ced505055646ea0afc4c3098228ea0aed0330952435a094c2b5297904862608cde81d718cc64240d381d6034c090818f1705048607580d3277a0482069c0eb01a6004c0948a4d0a1a4ef45b3838b0f721b7c383865f16e904a6075815d0f6e0d8c094415d81d6034c3298a4d17421434896833b18d903ae06980eb02ba13240c78651145a4ef45c340bb93f20cf405d920113c9057607580d3100e141c328815d02be06663c794c282bf03442368f0d02bd05760ae94c322ca1d8c383836d05b2197c50e415d802605720afc01316d905762648a0c81a7063c069862701a62932090c18f144d034e28380d30242530c8b287b1031e0e2c51541218026063c50093bd16c103ae0c784bb046d034e09080eb0a0e004c06991650f620e2c1b184bb046e19644364121824203ae1a080eb068214bc28386f10a5e141c00989d902ba15441a0852f0cfe0c6c283808d06d6124c3b087a10fe20f4a0aec34110a90486283801301a645943b187b101ee1c1c34b40f78026283c9de8b7081a7530c5078e3316e101562368250809b0c7c38340219cfe44c43834013809a18ec14b8021002612ec02a819315ad015614b8021002612ec02a804d061a18ec0698a4c80ab0a5c0268021002612ec31d8ba0809b0a5c0108193009a0684009404d8a1a0a5c010801309860c3407b82970042004c2618055061a0d2402684910a562eec194819d20f503de0698a5e80ab1904026c04d052e008402a801281a72114a0a4055894206649de8120809b0a5c01080130942064c56a82970042064c2a58197052e00841868055002612842a580d301ee01345cd911f10d2295a07bc4a10a96344430b8a5681a70a5c01084c30025015614b8021002612840c98ad5033212842a584c303c6295a010c0d30c7603dc02a815f0042057441781a189862bb202ac0d30c8206840af80210a962af402a81bd0d7506763f187ed227644ac0ce41878ec21d8c8b28186833b06140c3d13b0cfa061c0ce852682bf034c31d815e834b06944f2427b89862ed20afc1a102ba034c097854b052209ec1e186bb0d8a0cac0de882f05363e34098828f0d1a05340af429b8986320c8eb871122ca4efc52f427b804209ea148c1a102ba034c010854b176a130c4178197037a0574010854b0d7609ee02a91f084e345949df8a1a83b32e244ed92af170106f632d870b04f60d7c321872282e308b41c4415d8c82034a081c4bb1959034e081863501a62ed42648ba081a7040c31a80210c1205740b8850d1a3e034c5264171820618d4286815d0992350c0698a5e82bb040c31a815d067e05c468d84c31a1a197c1388c6d28d233aa0b8c50d020618d429884c9097634b41388cff1d2645943d8889a82bb040c31a81bd02e2289c0ae81a0837b14c415681bc82e305c40ae81d8837b040c2868531037a45943d88551099212ec52a865104e2447a0dec6350342057421c8a2d04e212fc52a415d8d561492081c15d0206278a0aec021020605744dc415f837a00a20aec1030a1a4f4c0ae8a61149a19f4a3a94050a62298c9d194cd08b2114c2a887af0f621e848b2849318010576328871d14a9015629280548207057c2868291277a0664081882f06a22a640ae429182be14349de8531049a194441784bb174a094e23685c8849b23b45dc415fa77a057a0d0c0550c8205c452f81710341078e9df8703227634b48eb8c828207041c36140558206008428681e3025e093402a882f04a614c41488a65099a28f4a5f8a470e9e25a2148c1e3020601544178021049a))))) (q (q (q (ReplayFast.packedGroup 6 0x50e05581470222148401080430026052c5b681430b862e9a0a1c1430a6214344f1846d02be15443d787b1227645943fe82a123c1057e4768b90828714340098a7f135a2a1454083210716050ca5f414b80860444319827a828f008402181470296057c41781790312197c26681a48313143426689e511da2ef20bcc4cd1515057e28680210086057c544824d13c5057e0a581470222148405580430b8613345d4414b828e010c13d4147822218cc28680210086130441786510a5a11a43d787b1227638ec546814193ce52445df4043808605042868531045a15443d891651d260dca021c043028e04440a58179277a298445d8780808705040a38111029602ac0bc815f0312130c9de850d0a6229540218325297d057e9de815e83134ef45314179a77a297a0afc5210b86130c52a4155859e0a2411891e2828f05042868111029614c40a381550b91051e9de814682ab118c377822c82974ef451c814b028214c4414850d1c761ec417c85508297052c0a084cd0a6220a452f414b828214c44148147822218cc53041438dae1ec20a0c0210f4904460888121174104a623993b881ef0a4407b4121824204442648bb482430444090865109762e9a090c1110242278c0868bb88243044401089ad002629fc283819882234ef452693bd27a24ef42838021002626e42988a0b097629543288a630086530a086c50711d9035e57a83df15c5034e25d8ca6819b14242a8847313c502fe12d84f4817b445488484231edd02ee0a18614815f11cc05e40ab804247c2021c70322ca010c83a4081869609f2021d13b0fe21f6a011c16f017d00860c7802300420d842a4868501a605ac0098043100e052c32f8489097205544a98075106e0a5407783ad0156148c2b34043808608b406b80810086032c01180210a9611fc309828121be3d6415380af01a202e47868b98815f515458340818046010c069822d0196152c23f863305023d642618b9a8047020401180430042152c23f822d015e194436280cf2a0e438a057c043045a152c23f808101a6039c011802101ae1a7c05780bb012a14cc3e881210d8902ee07480ba815f14ac021850d0042152c0c485510fa21ec43dc86c50dbe194c26080ae8177039c15a8c62810300842a5880701ae14ac6ce869f0292515402180230a1a034c23f822d0aa21ec43dc86df098202bc040839f08160ddc32740afa2ca004c05d84a30e0e09c45b940238086032c01085490d0a034c0b5854b0a4611fc0668023021a0e8405780e706e2062430a848b0a06103c20c94c1045a0444286836e82231ebc8d983d8815f201ca2a8d9d0d3e14cc20582110b7202bc20b8264821b034c01080cd021a044424488a08223008406980430046033408680e901ce0ad4088804706e20eac34692c28223318c086c043045a152c23f80cb0042004c40394551b3a035c0a4815f1e2a130428740238086152c010847f01a6148c011808101ce03a415a8229093e051c9e14081900e0aac6ce402381a60084021854b08fe08b406685230196004c04080e701d20ad4114849f01ae18f4245837706e2033c0868c63012601141428009004609ea040c0d30042010c2a5847f045a0334009880728aa367406b81490d3e14ac0b887b10f72459436f8080819b1a9c1ba80ce8177280c9df8b6281034b0c06687ad0945010e0c780d30042004c2a580430ca204a44034043808611b408880bb0042035c069854b05021a7c0a086c50102436c0a484a9206d0506140854b0026034c010833706c21a140b58653028205e46ce86d112a6496c14a821706260a940e841798732059421d41418a9612044394111802602ec01080d30a961a7c19b83610a921a140888d9d01ce03a415a812124b253e48dd81d90916068c92d412186ea1eea05dc0d3004218cc06b80130176046c1cc81211b3a1b444a9925b028221748cc863d08260d3a0a0c63306c21a140b580810d2a05e2090c3990d3e18cc29085490d0a05ac0a494c12586059411185b90811046e26181208177008434f80d30282367407380e9056a18f41bb811b04ca16e405d8399297a10240a3c48b0b0502ee01080d30c7a0ddc08d834f0c66010c06b84c3098202ea0a0c0210d3e034c31985210a921a140b5854b02920504a6092c3044616e40a38399081251540738582828f0084342854902d6034c290863302924b0ca608147028202fc27c822306c216e41bb80130a9612040c4816102ca09bc27d8285074a07fc5638d731bdd02ee33881bd18b5010e02181e301a6118c12f8a608087143406b852b008602ea0ecd45b237502ee0c980210aa21ee436f8a2b03b2194c05d4179a9820a54783404380421a7c0f180d700260cdc021850d0a5600841b085490d0a034c2a581111b3a039c07482b50aa21ec43dc91650fca1ed436f80b102f208f42408399297a516c416848b0b064de211ec013141600846ce80e901a6039c15a8549158e39741d28009085641ec14f8615145e531464241118a4205ac0a38141022202fc965831309f2084429983a5105a52dc0e88441008224b20f1c02101a6152c31981e308c608f41cc869f0fa61014a2a80950132496c971860508890aae0a381652785090e0b0812d024e10aa0f1c0d3004218cc28680d70a56078c2a887b90dbe090c0c980bb1455090e2fb8d9d01d2) (ReplayFast.packedGroup 6 0x130c0598633010102ce0038d42811b09dc3c64081800e347a026c0eb0166063c07b8081011a14ac0268021021a040c236850d0b92301a081c04d13ed0206026808113ed03de026813081031434040408d809a0d4a040c52f009a02cc0c981050aa21ec48b281bd02b101360bf8081070e0132040c04d010201340a180b303260134010813f0ed603da040c34b0042023409f850d098618740408f411446118c08486ef02050436003854b070503de09f8a6101ee297a081ca2f145a18cc046c021027e12ec513404d8166063c010813f009a02cc0c98103021a1b34010813f0a56142c3448297000e22e4224808c821b068c081c04d004204fc0818121021a02cc0c9850d062e1ac2086c00714d218cc08641038166040c0c78021000e152c1c18cc2820705fc010813f000e040a026c0b303260a5c003850d004204fc295814d009a18942398d02809b04fc295850d009905fe0c780b2829b001c010813f0a5602cc0c9814d031e001c7438ca10a1a04a441c414d831e28c20a1c61d10b5043600384c314cd02ce00380b3061e26e4059c14301660534075810d17de05fc603850b11d905fe26186331809053609880b38166050a090c0071a3e1dcc090414393ee0b9c0834131800e3022083c00714c503de25d80b58c662932026c007141e05fc3124007800e1a142a580b506be0134009941d002a01e408380f68247286c62b946718c9041e02680130c6a04fc32082a881ef050c3ef8238814709dc0514079866204c403c828f1f1a05340e0404d8042013409f8123188e03dc0d0810711e2304a083c0b5009a04fc2958123188e142c5058813185a03dc0838aa9034215443d887e5098e17d48c091651ba202c43dc86df000e152c06781ad0ca6099c6228247069e200c0dd8b108247008409180b5064e013409f84c31889048e07b804d000e048c11b852b185a282c28484730e5103de0268007183902d6026819302850136010814301ee0a5c0ce80b50a1a194c0f38a61009a32120f3c835004204fc25d850d0a56293413685c8833b001c0a1819d034714344188a2a81a70084069813e833b001c14b80f7004232fc05ac3610d4e194c19a84e3016905564de80dd153d004606d801081ef00840d1831703ce03dc0ce8155066a18f4106850d07161ee436f8707114a320c2738c04834705540038cbc833b050c010800702aa02bc18b8123046e143407b819d0f621ee48b286df0e0e0834452836d052e0b5ca338c6717d6068c59b420d82aa297a057c123046e14ac2868a2d015e32720f3c021055204fa0d1c2770345078e65481d18ee600820ded46717d1068e105934f066a06b40a580e910a60df4a464159864227b20aac4c301d5050e00391f08247005401040f78246001c0108015046e14ac07b850b04a503de0108007002a03dc11b41238042001c00a8237052e048c532850d07161ec48b294c30c1e348468281bd0982338a091c007002a130c11b40e3828618842eb40078042001c13c82ef0e9a00840038279065a34f400380e30042068400a882f0a5614342a887b10246008400a882f01c6130c625411b85260562071c0070a96046c35580e3045a11fc010827921c5046e08d800700420cb413c8d3d0a1a04fc0ce87b102aa03da0cec52b0986226a0aad1651e02183c680411b800e008419682791a7a046a0a1c8470bc1046e010813f01ee0a5c08d82a90a1a1e3c0de40f78986297a003c18f000d03ae09f8020800f03ac00386ab0a9603c4116847f1f7e1da42598a430f0e26e2075c00701c71aac0898142816b15241124007831e008405a89f7065a038c69e80e30dda0c7400a832d06aa1a1454d8653000d038e00a8731105d02d601080b5002a20bc295850b04a60ca428589b9293247da05acc0715de2984059c50d104d004607189fa800f04fc078876908da12ec0038c6d17de068c59e40078a560a5c0e8800716122f441668155027250840ef81e71f023e247d680111765001e05980b9016a02c424883210a1a14ac14b862d10ea0d240038711098245948f08117023203ac33e86cf0da603dc3bc81a30722319462c8399033a07646da921481d703ac0d18b5083a321a43eb8c06834b29341618a1a83470b341a48654819f2ccc0674199994e12ec65841898c3a2f7a0afc52f0a1a0e120aac289059a0552011c0230ced025e04b84b682ab0d1416040ab89e602aa0a5c16d0aa5051e0b5888482830c745e241118182083207bc02d0d95033618d82ea815713ac14640a3866212ba021c51117cd008601080430146004c544853101ee03343d8916508ca4abc05540f7808605045cc40ab8c1e2dba051c1110a46050405580430026028c2e1814b172a2da452a87270481028e0af8043028214c407b834d0a1a028c4f1414182860664417818902be051c28681110086004c0a086510cbe06940d188bb297e2dbc5be8117064205520d1c70f16e506660c481430a1a0444021801303321a843d89165034606f44158b6e837b0e648f08839022e02c4323859d03b1068e021814302be062435081410a1a1ebc3d8913b23ae20ac3298b7c833306240a181470a1a010c4188b8e8313057c2988143028e1434088804313ce27740bcc6ef08c617220a0c15f0286010c0bc850d07161ebc3d8913b105605020bcc04313c5057e01080431511)) (q (ReplayFast.packedGroup 6 0x6160c88ace81a71504180820b041e223a05ac0b51372064410b40b5842e06540c38a2b030a298c05a85cb14bd02d610b81ad14c21acc0d68a611456061c05a8a1b0c661ce452640b5835a298405a8217035a298428f818514c6061ca61870322765344a66813501a206744f181a113ee034c92b41a1830a0964531419d8cae15e20c2c19d14aa06140ce8a5514560cfc0c3821709be2984354865f02b606920cec21714560cfc0c3819d14be137c16c8733097e298450d8a4d050e278c0d085f71c86290a0d0c9e3145612d44fb419d830e194c31b8a1a830f06740d78a63030e297c4268a1b020a06ac0d041af842e065451581af042e04140ca8a2b030e297c28f86a906661f0c8d486410c7e1e444fb8a4d143612fc1698a55037212d44f141b98c0215f20d7c74914c1061e082863514c2061c0d6c7491455068617389f6833b28ac0c3c195042d06163288a5e83034f7c38341799e860daa0a0c141020e084435a814c8283050465e86b3197d050635c86b71a81043e0ca8c9a81df11dc09440e981a204d416480d385ee15342e3404b8096085a067c66f039d02ee89c81a2809b05b427b84fd02de043c014404b86f2009a003c20d009a041c00380af01a60c6c05d80b91b621c24379865f009606b40689406817707f416c81a0815f020410b404b846e041c02680d30096009c19f85370d0205041b587612276484c0c280d1026a02ba003c007032d012e0dc82d9035d001e026820d035a03440a481070cba012c05d885d019e039c0749181069e0a8c003868d031a00a40df859703fd033e083804b019e0c6c0c381bd02f2020419e93e50339033e106804d020e05240d680d1009602ec32e816b05b204141ad8c4105460ccc15d821501dd02ee026820d0166060406780d30382378430c828f0fc61fbc92b87350dbe0974114404b809a08340a4804b01663624069404b809a0834083864101a6001c01386a30bd602ec0a4885d2436012c18391b100520ad4543404d847a013411e822d04c208f2106c25f047a0834130c081030d0836106825f047a08b616980810459097e9b1824101a505060bc82d902810836120820c84b70ffc02392e0833f19bc11c413f87c21eac8c981fa820b041409f8aa8820b041460e833f06364504505415b8912147c341853f0fc2056c1a185030bda15f2082c1950209001e003819e84a7001c3a3424d800e0c42120c0070fe5009e0038026847b001c1304239800e1dc2118c007236908b60038a188453001c4fa4225800e25fa10bc00714b108460038d36841b001c51441fd800e33e20fdc00709a1079e00384d283c7001c26b41d1800e133a0e7c00709b107060038a4a837b001c68a41bb800e349a0dcc007154d06be0038ae88347001c57341a1800e30aa0cec007187d06660038bac8327001c5a44187800e296a0c0c00714b905fe0038bfc82f3001c5ff4171800e33da0afc0071a2505660038c7a829b001c69a4145800e34e20a1c00719b904fe003819118790236046813f03c240ec25490f4827f428c254901e811b3f54838406d80da4c2a00ec14312a209dc09f82f724ae05140469235035e00740a884d4828b09dc0a18951028a06bc2db92ce828b050c4a88277027e0bdc3ff414382860bdc0fd8df31015050e13b895103f6082c0528017159a490c179837d037249d42ca81fc827f082c36c9170826311e494041298a3e1acc2b041238d0e0882090c1cf02724072086c377275904260038b46820f001c65a4105800e30f2081c6f5067e146418d8dd3030e051207bc693253903ae351804b0af9035e86590c507c2001c86590c51fce1eac24b91ac81a7001c5048a2905b2296a059c007107d02be1ab864d211a09d2044c2850e7902060038180809b001c3ab4021878e022200ac317002714dc340400781d602cc00a92b7016600541a080eb0636035c05980d30042004c026808106ba02bc17780070a9632141ac8c65053a048a069c015063602cc1a080eb01a6035e8998e7e81a70084026808106ba02bc50d40158042004c00a80eb009a0bbc26181990c7632f2059c02101d6001c26181210c76350a057c1491e2102060108013009a0bbc8f840558d06052c03c4021816602bc02a804d004202040c7869d155102ce057805501d6020495b8c1c815f015462380af01d6124402a84c307c902be02a81d11865020602a80071891015602a804d0042020405780b301a609e4196818f0e8a2bbc026827906a244da069c055010202bc05988350a1a235465f40b381d6130425d8a61149a02cc51c40af80aa020405780eb0a5611240b840af94c21cec680408181d613040038081015e048467080b38a1a03ac2958178815f01540038d4481030c8428680eb0a5601540038081020e204c6814081800e342453481291105015602a832f009a0d440108279190202bc07584c300aa01340108015000e02cc28680810c1617840c780b110721c0c3f88e5501ad020602a80eb0986008402682790166082c1a8818f010102be07584c300aa01340108279041600541a88007121a063c0598081183613544a84081a23e057c4dd873b15a1015604080af01a618cc07584bb0a1a015452640d38c66034a057c0eb0986008404080af055204341a0850d0a5e447c7d840af81d6130c01081e3021a02ba040c0eb0976) (q (ReplayFast.packedGroup 6 0x108468b40af8a3e02ba08cc05720e64cf42148e4a822b0ecc05f410981f603e476e41078816045405f40ff81d23d7420e8f5e81cf127405f40e3871e02fe06880bf191d037605c950081a3065400340bf816e2b1405dc153016902de0c8800680f3507403c40b389d24aca044c0b9016e2e4a040c93f0b05012e8a685a304fe47cc20983aa806f03540f2928c804f009c05a401581b602d2003c0b501120054013800706f202ec0594007804e005402581590d561a9c0408107029a001c082833b06da0c5c3b0946d058600740af80e301ba066419a80bf0e6e045c0d38037016242040ec884104960e640bf820502861204905846b1ced00de0448027002a1aac083804b02b2020408286a7000e0ceca36801d01ba066439b81a7062e02fc08e833501c60534161815f06da1d9c379876322ca1d84144868502f6062426e82050496030c06080e7006e065c1b085330626367414a80d10da203fc854827703be0422073c01d0d1208942f485650b221f3c3e686d5243e076c141918104ca16a431787a681bb038c0258159004e0054353814d0d56020408282c302be041c003833b28da0074044836d0ec6459418b8219016e039c1428281031205d4104811d023203740ed819707a21a7c87b84872151038e34980268113005404480b5004e02ec059800701c617d49cf40e3811202d400a80bb016602040838007020a012c0ac833b0e0e1d8c3b083170512393486687550906066406ec21d0e6d02ee04080270d4e08440258159020e06040824089816a00543a682110a320ca433e804b02b2009c357814d0102041414491770fd21fb43f7874122564e6c0d3818f03460d149db8dd10eba0664058820525e100560258159028a00540dd80b51cfe1fec36f80890096056408380810e0e0412044c145002a06ec0c7804b02b252240d14015828a02d404480151d86068a00ac04b02b205141a3818f020e0904040810505961c1ca368763002a459414d94c302bd022605a808902fe034406d94590345022604480dd016902260a2808901c6063c05d40e38112051405a8081020e012c0ac8105062e0b2c1174089849e094a025c04b0112065a025c0b50112068c02580e305ce0512071c0b50096009c04481a3015e0414355821122ee1f8c89d865f282a06ea025c027015e04140bf804b028a1aac10891770fda521c89581990c1e374400e80b101c5012e025817f0236053404481a3015e041434d8e55291e093438181090c1e0b6c00e81410332082c60d4141843206a40e390608237009c1b18089034619b43578141028a146430b817f1caa1a7438193b7033102260578105011205fc0d280b5031e041c18b88a50ec64594a61815f029236745cb80150a9205ac32980070339039e18b81a0811306942a4865f037605243298d9d029a039c25f815f048602240c681688113069405781050ca605340a48d9d01ce02d40c780b3020e152408488030ec645943078015023606640e38088834b063c0a280af020a0c84083834127fe02d40578105004e530c7a6815e834302dc103419d816a009c1b186c50c7a034429180270d0a1a4c1a784130a0647cca2d84410162118c36e4147a18e12a4817411b804e046c33982408237082c0a383350c16138c08d91810bd6030c430864a83130cec38382cb05121d2c3b084e10ea9061e2d99300827f125c09f41858c0a1ba20bcd1d90752011c0b4417182e23bac7cf81df1f2105c60b88ee303c23b820b8c1ed0cc5010e0218b2282b7002482a82991e09045608a83e907ce0f3c792411589de0fb41eb910e80870454021410f83123302081c2f528dd03a687790fd083e3d82021cb5100862cf202ac53b10f900760ce80b502e2326c0878cf3003a0154632819102f22b3a02ac171016a043c679801d193606140748105030e0b4459a833b0c6a340428c831b23ae14dc09c871124d645943f28117276e37445cc80b1036e4e0c84d401d993633fc02a8d03003a040c0ad84bf19d5040e0b880e9020a06441ad8acf047e0cfc29b81031a01007602a8d0302e203a4082831b05a60b746328b3503220d6c567823f067e340428c912d00262e6400e8be880ab03a4082831b068214d49cc87fb06ce1b7c16982dd294622946328b3517322fa402a801c821f02d40b88c9b021e33fc0d08d03030a03a4082831b109a14f4632868102a20a3c92b8be8834333fc0b88c9b0636197c632833b05a6064467e8ace821f043c3288d02821f05c407481050c6a340428c831b03222b3ca20868e81d30a5c00a810f02e100560828171016a069467981ab03222b3c0d68cff01d200545f440e981d206820d6c1a519e605c40d58191159e14dc19f80b50ed6137c6818d01050e1c5c5cc8463016e1b1a0d5cc650596061a0d2c171030a069467f82d9095602d20d2c1870596196463240e982e2064456781710d66147c3298d0301d21c448b294c30c6633aa074c35729a203a4a6641a18ca6340c1a08d010a3244b40c38b9905ae007459a41798636194c681834d02f1061e0ce8187193506760ca8170830f05c418d8191159e0cfc1b28761227605c40c88acf26be02d20adcc9b18ca33fc0c38105067605c426f815b0462340c2e5818482b70cec26f8d0102e20644567884d0e66340c0ad8cf2830f319464d8cff05a60cec32094ed1a01) (ReplayFast.packedGroup 6 0x10e015804b0083010475a817b1ad501060c7816b1add005e00c80070abe1984995801726ca4724015800d2299005e00c80070156198499586950d261aa42af81910cb20544213810709f2059c01382091bde4d0432586230b4a010c065801710160104099809b12a201640cc801515ad010e021864d0495010e02e8043011202d2055c019000e065432c865f0d79017606581991736010e02e805b03023db2013c04722990066013865902a214fc05780190a361f149be81950cc220240b4812f0c36010c32382f129de07fc63580310cbe11f48c181430592495c18180aa82870c242e380ab82860a0c2fe81ec808746a40c2847c803302bc0c8865902a205a40ca8aaf0292039c015855b0cc2472400c82b105663c4449981ff18d60c0c18283c10156010a0a4c2010a7e05248e880192356062a0a4c5970972062c2748148815f02bc0a88661039e08340c2861b235108360a8853f039e11f42b040af82a24d9495a86590c924d9405786610a7e158432c847d041a06148d5420d82a2059c95a828f129a0bd454c4209851e0824330853f0cbe05449f1949d1e22495c180876d044218a49b290170be5082629f8151025e4df49b293e2840b441c0d1911303fb165c8c34073888e1efc222841300e6109a0f7c33b08b907b637d89c283c714d41a084da838b1474917413b8276062405f9106833b067478e81892205067605f817f1e45046e1e0937681ff067405a40e981d2046c07f41bf837e442c0c78f20837f053405f8f2a82f340d40b59032815f0544003851d0a3605e4057855b037e062c01541bf800e05440e741af820e157c08ec11d03123c9c0bd9112835740dc25490da83274d9c06e41638f12037209dcf2102fe3c9a09bcf2d03463c82099c1331f7606047dc413382d6061c7db411d9e5a061c79340cf81b629da02ec18703463d9202dcf6703463dba017c203026500b6930879e80071a8c6ab4001800641a4000866d02c6165c08e4003841e0006017900f20c2000415e90528003058c77a906100ba41a40f7817b005e403c02d800100421b8c31580d520a500060b18ef520c20174834817b005e403c02d8003005a00cc7a3906301fa12a483283ef001200040678491155a41ac2c4803720a5000602d817b01fa129c0f787970f3e03cc37587530276000417082df01f6071207ec7010371017683081631dea24ec0b18ef5035e00bc807805d26a6058c77a805b07e20fd4831803300421b9c2cb8675239a08340c9405d82c607e2017c1631dea06bc0b18ef50356418c05f802f20d20fd400480770066078c7a380fd00ba06fc09b405d82c63bd402e905283c7058c77a81ab20c602fc017906907ea002405a80fb043906fe37391cd037212849e141ab805e41a40b18ef50356058c77a802f20d20fc40d7c1e320c906ae0c4932720c900be0b18ef5077a06bc3e3802f035506be0b18ef5034a05ea017c1631dea00bc10241aba506414c0b18ef502f601740104163837e058c1f9906507fe41a42d681ed20c219bc0dc8797244608220b1c1bf0356058c1fc821082c741940fe81bf02c6419483181ed001205948078ea90efe47340d7420983da06fc0d3806b20a506be1048497037506ae83181ed037e06ac7a381af20ca085c111821b0efd088e0b180091d52403c228821da62e3e1a10bd063035e07f483241af837e0fe483481671fa2067c83041aba0c606fc0f6803902c6002420f81ab092e08220d5c1af035506a60d481afa32606ba0f6c163094206fc7e7906507f20fcc3e94163837e10041fb83fd20d241948319061033e3f4410b81bf080241a4830866f07fa418c1fb90650b5a067c7e88163201e06e403481ec843747340dc42178952058c80741bfa6ca41940df8181090200220dfd36520ca061c834817f20c61f240af852103020024214876f1046382c10b81bf0015085e29f8e4a837f06fc7e14215808e0eac2b992a0837f12840df4211a0d2083e33790608413059c7e841e38312082403d808503c6418c1d881070b3219d449385de841b19d40dc81a9094212444a187170c890826003855f20d9081e0598426840b05847e841fb8cde07ea0fec5b520a507ee2d681b903db1f740d341e3876201ec1c684090cea0ec403d838d081216e40f185d9124d078e1d8807b071a129420441138d52044a03cc35700f1077e92587c081ef0e6434180f70046104c048852883b326dc65c8ac882db05bc0b6858283a3011c9c541cf89d24d9421341c7808e0ea4064c51b01910706198824882ab14fc0aa937c837f12a49339064837b0f1c2e241bb878e07ea0dcc3c703c506de1e38394835f0f1c1c841ad878e0e4a0d5c3c703a106a61e381ce834f0f1c1da41a5878e173205fc3e3017d068e1f080be834311c405f419d88d602fa0ccc4cb017d065e1ee80be831f0fa405f418d898a02fa0c4c3d7017d061e1ea80be83030f3c05f417f879202fa0bdc3ed017d05d61f580be82d70f9c05f40378b5e00da067c3ed019d02ae28080aa80c7018c0c3415f8b32096a0acc1230445055628d853f0912170424f91c9001a012a008c01102a905361ed80be8293086c8d4400b801608dc9d2882e828b16e44a44143885a392a0a0c811088d042628d800681173c540848ee71e65016602c808b137504760fc92e2805700ac20680be8237)))) (q (q (ReplayFast.packedGroup 6 0x21c324864b0482179414282832306052c1ab858504e9021e14b8cc9036a160c10f80a91e7d018e0b384a102ca00241fc809507ee008c01e9005201210747e5816d0b4a4bec0a790090b1e377c1db84a11fc60af40338063037219b480582010c8a0f0420b82a280c71e643cb91a701e64b6c0d6403d892e04fc01e81bb0f32469c37b81b70b0e164c2c7904d014e424a002c00902ca059c2508063012a021c20182090112023c0498497027e00f40dd8799234e1bdc0db85870b2600148229083014f029c97e4005807a125c0dd8799234e06dc2c985870ac61e5c91186f7027e069c002806925ea4064053c2970395024e80584a10cde06e43cb879d24461f1c75c90030b5a069c0348fc4811f018c0438403041244340448063010e100c10484a10cde06e43cb9223220e059425085ad034e01a4821408980c6021c201820902ce12848808ff9027e43ca043c0090949018e004935300b60824026c06302d60132031c063030205348824063817a442202dc05b02fe068c889400982ce026403180090412181c043866d0cea016c0bf90030472444a043c1fd00b605fc10240638132024c0b2806304e24532031c0990062023c17e809302ca059c8e4815503290026011800901320594112849926ca12e202dd107030e4432004c009013211f2004c0b502ce0264049938b02e2007404c841b010e076c01181a100b607dc0fa800921aa038c0318219048e354c17980a701121c7c12291cd066a12841cb81e680c7026420d81a100b607dc065897480b70264047805b0836021c0d08063250a0132031c0990836021c0d0805b011e44240bf9285221d016e04c81a10836021c0118063058a02e402d40638132068420d808703b60324004806301b102f60bf910e80c7106c0d180bd222e42ec7dd80cb00c608648a540d9a2124d9402640c98132068420d808703e209bc1398bef01c64352026c1870346440a021c5bb015d01060209497001e09040c540419992003c0118225002e054432f8661051e09b427484fd0082059c09584050b3205641d7814125c6495c07281f925ba18a498e40418cc205442cb8e370bbd003e112800f02ce058409682710b820134007816104e204bc0b3804307720ad40208051005501060b785c1021220b434181c304c9003e02182430912008c13385a3001e0e84020932f04e216e40a885ef01d61992020c48904ce003c13d83f32115003e24482670086089401881fd03a2032413d8041001e003422b91f28087122411280d9297e099c01881fd074a09ec2e092a1008503661218489044a059c097812701b20e6407b882d005503660b08271044a17040968167009b00c40fe80428093073c0b7916e8047089402681cf041a054c2ce86930c8a0344112804d039e08340a986930d7a1a142ce84890cb6191c664845f01b2008c0fe80490085013600e80b5009a17d4045c0dd0f0a1e2c89d870d0261020e00e84670169013605a804d03c202dc06885f501062b04569819328cd020e02680b701a217d41208abd02c60072026c0b701a22af413e81e102a602dc02689bb137e09044de86ef15ae07bc32f89b0809b054c13f827904fa1654140804d25ae0ee40a481cf03c202dc2fa8225078a05a40418503082a104c21991cb024a15f40458aab05b22bd2041c083244101360e78225080a0214217843f073a048c0268502850308940b29087097109fe13e827903c2054c05b80d109422bc413d8685076e09fc0b3809907e6197c5378847050a035a13fc225005610fc1ce843d009b01346a4427d844a09e40a9803103fa09ec9b28041087a00aa13dc26d02ca041a0b1c0b90b0221ac3848163137909e6244876d0165078606880b7157a078405b822515de075c349820c83c30d0434d815301a217d411286890d7a0834282872482a702dc112812903c22bbc0f080b5044a04a40688153197d078605a85f504f207845ee8d9683c309e432880d10bea330419f81e084f3194405b8af101a202dc55e85f50682078628c872482e31224133415b82b605c407c80fb1dbe3b5c0f08ed88113032c0539134800f0224003405d80ba001a039c073000d07160e2800684ef46ac0034271a56a001a103c207000d077e0ef800684db109c00340c98192001a0e3c1c7000d099e81580068227044c003415582aa001a130d1af000d097e7a2800684bb12f400340b38166001a077c0ef000d034e0698006825304a4003410d821a001a12dc571000d09663fa800684a71f84003424d8f82001a125c887000d090e3e2800684831c5c003423fa112001a11ed38d000d08c69258006845f4994003422da412001a114d1b7000d089629f800684471504003421d8d52001a10dc543000d085e23b800684231acc003420f8d5a001a106c561000d08262af80068403157400341ff8ab6001a0f6c557000d07a62aa800683af147c00341cf8a3a001a0d7c0070abe012a0cac57325c106468e7938080db01b491f418580e21be2073c40901cd05262ca81d6828702340f581dd204d04de421883b1ae102fe0d78006815f165c2ee40ad8002240c0ee81e91dfd02ae2ce885e80eb01d48e54089815a02948db405d891a109a02cccb90039012e09b817b017e443200cc18f0302053478d401782a2006401880070a7e157c00b937d0cc24d948e4800d2656) (q (ReplayFast.packedGroup 6 0x594002815d046d00e600080d1000a08dc01c9267007643642548165206900ee0029267030e082486d4039800a000486e818724ce435a000c0d1013a000425092f902ca00e419181aa8003128497c8401000205940ae400182ca0ffc04984010132128497c8167000217542ca92c3092a0f341118083093201240404001813e05742dc81450bbe19b404184970836073c11f825d09e6110c2b48001007606a204fd0d3095240c204ec005046d024e0b38fe901a205341fc8167000a08dc0b2892a811300ac00287d2808b435486e90c9033e3fb2009c0d1000a08dc05b816700f619b40498463013a126c02292fb0b4a18ec11e809f002619ac2e081aa802703440028237016e02d4086808918ae2ad40098bd081130b440448abc813f431486582391fcd027605a80d116462c6c53b833b0a6e033c70c409381a2001411b80b702ce02745918b1b14ee18dc09c810502f240bc7e390350c7202540cf809303be40c204ec0d1000a08dc0d5849b000a32dc01b87d2811304845ef4009811204b4004409b863624e4a458af08127034453b8b5304262c8a047c40126a502260b883a50011021e00281db26a606ba012c025047d01ae21e83ae802301ac008407f8b4608c497d895f231a111c7a4406b80d6031a009c31b002501ce18d923a80db0594046406ba56e1632034c0d126ca03fc0b28005046e19cc3e84067a096065c82740638b6e4702030c1af00550176112820c808f0a143068282807f00fc2e091c9001a4e2a01fc1cf0852046a01ec03d031e0624888403d9e4e060479540398ae619d4057402d8a7604548e191da804f075c8d440258b2e0c8a00cc0190339005e0688236801308942f784b100910016004800502ca00dc138802707fa01742c18023006a005c012802d02be059c25090b71fbe416433791df00fe06e201ace65268a03040e24017800a0594004803704e2011c8a684a102ce05940028009006e09c40af802d004a00e400b805d01a20ff42c18023040e027401e90bb204e00d42d891c5218100d60858069006a3aa43be877f239a06e40dd82d305aa223408f86c8807b19bc2d681b90f2e1e7491187c7034e01a48148589037900e67e28fe300d207ec0c3401782ca0024002803704da13a4138805d02ce005c32c861b0cc20ff42c1802300723e340d840398b4e39949a280c1028100d60348034804b05940048005006e00b4138815f214e00240028037005a428c0b28009000a00dc01c83fd040e008c02e8583005a09b4274827102ce16b41fe84a1203e3f6c85280691d521dfc938802500e64b0405282b7238a116a01cc02d000a0594004803704e2057c8518187214d00b60b28009000a00dc138815f005a00e401e8181030e096c880403d807200b40b28009000a00dc138805d02ce03441fe85830046081c25085b500d6069c3bf91cd03720ff4012866d0736071405280c11cca191432586951f1a0a148e290c91f46114c8674039805a16d403581650012001401b826d09d209c40af805d02ce0344250802707fa160c0d380230efe1e0c93891cd24c206e43378039057a1f5496081dd1fde3f6401292ed00e500e61fe803704da13a4138815f004a01cc06082852069009e0028165001200dc1388026805b00140b28009006e09c4023914d007200140b28009006e09c40af805d02ce12841fe8583004600b482290470cde16bc0f28589032206e2016c09d07fa066c13684e904e2057c2508067057a00b4800810b25821bf4364803b004a01cc84180c11cc900b633780d5005a06e201cc1650012001401b826d09d20174138804701a245341fe85830046009403980c1050a431a01bc04700e20fcc04d4003844a13e427585f10972000c106403582164a4c0d34005806a4d940024035800a00240b28167016e12841fc809507ee008c01b8035007a3fcc7fb841d00723ddc030808701ae08647fa858b083a08cc7e98e71007e1de436a8981243d018679e80f9016900e6036822f003900d601b800507ee008c1fc80b7006a3ea4036822f01d2007201ac037000a0fe41fb802302ce3fc40b29039021643b4737816d012a08942508061006a43cc10084ad078200e415b81570e5a160c37e809d009202a436480e91eba03e440e4039a1da471422990f0806b3fc4250803500763d7483780870466035a01bc00507ee008c0b6809507f20edc038800902ca059c05b84a1007200dc0318e95207e042c856819b057a019c96080fd0dfa19b48868201095a0f048e58fb501121b2401a803b1ed241f4054814f25f502261008023012a059c04e809f0b063da40ab8cc9159a021c332811309d9018e250866f03721e5c31580632082035485740638b12128433781b90f3201f48ef879d0f8e1e5c07983f7034a06f40f2856f0b56415c81090b12132042c93f8f9900c204f40708227006a3d4c1198086806f3fec7e48ffd0cde162401b8fdc807300141fb8023012a0fe40b3817100120594250803d00c619bc0dc87990f3a469c3e38eb91fca00e406f8fe08073128433781b90f3a1f1c75c87990f9600e47f0858b083a06f42b585f904323ce4043c0c5019602a412f40638942059400483f9012a0fdc011803d02da01c40b380b701a2377c8029009083a163c0318fd91ce200fc3ba8779239a1b540dc866d1fde402c10083c12396) (ReplayFast.packedGroup 6 0x85c01081891de1008600f904f0026412c1719036803f004c8258019042e068c0c3817b208641240e68ef0803300947e6801f1de200648278013209600841fe9043033e40f2012c01f02ce3bc200fc07b02d200648278013209601ec00f805101cd008600c904f0346061c0bd90432092085477840198026412c00c840108f900667788013209611f481b80d1094a004c82583fb208600cc1fa904900be076c0f98021205a40f480d86e50ada164c03e824f23ce487a009c083002600640c090488033009400980192086118c006d1d1244e00341218ec4804b004c0b5904e8027073c00c904308c6004c12e82230436009477881d5209211447c19145089e414401594af245d00ae2de91c0804b00ac827846300f60094083402b84ba088c0098942803305340178083002600ac1c6846304ba006411f82230616018c7c1845320a100be041802b071a118c1fc825d047e41241118063089e4142015c46300ce020c009838d0fa50096012801f803e40b2012cef12096020c0ba8013016a03ec1288f82803f3bc40bd8ef107de410c00f866f2079004e112825c80231a0c1d38429000f168c28191f309c9000e1948cbe8003000c0ed80130022085c05b802508060064022859b1cc217440038001007248a413740258022085c00980570006076c2d3805324fa3994198802b02220094024802f020e0014048816d1036000414580790b7a199c339826f00fe13cc12e400181a2076c1418000805f004410b80130b4e076c73280250b720122012c011042e000c0ed80130b4e46340178001020e014c012825925c500963148024805f004c0ed8e650456169c8c6802b04d6004c0ed85a7231a004410b8003005e0004083402f86be004c02b81db24fa399403c85a7039e004410b83ff09fe051402e402b80220e6400981db1cca49f402985a7042e02dc00191ed01e2082c0158107006e00d4076916d00764bbc0178269004b0214012402f82d22424017403b8416073c22381c10a02098c1018af2806f004410b801303b639940158085108d00ae0e78011042e02dc00981db012252bc8e5844712be0002008c0130006076c0088ca3005602fc30885e2805700dc00c40118006076c015801126a60132008c02b0026000c0ed85a700a649f499e8641002200ec0ef85e3017e1a8c06881db00d6000201dc1db24fa4cf4068825680234cf40ed927d1cca19040e780b700ae03441068243044618ec11b85e30266199c03c8011016900ae00980570006076c01585a724fa4cf47328437085210d4198820903d200ec0278165008e4c948f9404fa6a602fa023c00503a500ee06880d304920a0c1bb824a8057000c0ed802b006f082409d402b8412023c02d40138056004c0004007800e4512009c02b0026076c2dc80d1050a01c42ba857b0826212430192c70142097a015c0650026000c01580190b32076c0a2402b8026076c10b9352802703440018013000a08dc0158165011a07ac0f28f4f20b100ae009800501a208dc03680d10026001411b81650056050c0ee84a9216d00ae84184a92031006e06880db1579004e0838217017d000e0e781db0006085c01d8013009e00ac01b80d1016e01dc2df80810036111c123810300ea011a00dc003042e00ec0ed8013009e00ac01b807700c20eec1ce80f5076e02dc1cc80b502b647b4247801b087901de068800300560e6c0ed80370026013c01d821700920202015c5c10006004c0ed804f042e00ac00292aa809f16ec1f88229045e104c2e887508027013c01d801301a201da040c1db050a483203bc1db050a126a027c0d1002600ec0ed8285210e02b2009c003042e073c02780130b76211c89080718b2e0882035c28306be011a009c04f0182030c01d8003042e076c0098071005203440b38005016e06146a6849b008e08ec17f84990b41004e02780130005018609b840718b9006e0f6801a809f076c01b803b00060fc46354049839e0884423930e8077076c0018049007501160e780448093085c0e785bb07e2166c1108045882644842b482608077000c10b803b07e6022201dc003042e073c0ed802b07360e74732881518aa463402787bf27261d640244039846a08cc1174025844221240e44003a6ee001400180610006489c043800303b606cc012400383b6205c0ed803b00d616fc01c80450102024c0e78447250a01dc00192728127076c01b80310862207c93981cf078102062d3933d231a0e8a022d273044a076c01b8045102a0462035c04503b6169c02981c9109201262e08220808b076c01b8c6a8077076c01b8c548073167c2bf4019880a0062009c217005500060098049008a026401d803908c60004044844b0936020493e80791cc9004e02480450132001401d803908c600040448165089602dc04a809102da126c93e8e650b4e08c404183990102024ca5791cb23da111c247806b044607b40098666812709bc39592a48103011404c803b016a02dc3b480f11f4607947ca4049808a026401c84630002022401b80d102ca00140248236808b00e40008005030205ac93390d8807702dc0688005046e02d4591831b14ee033c2f34039807200040b3803b008a0fdc0688165000a08dc0a3816502ce00e4000803b008a0fdc0688005046e24ac04f819f009343642549034807700e406883fd07e6))) (q (ReplayFast.packedGroup 5 0x2c4664822f012e00d401440158e061c3489d87ef007241ec660821d197d004600a801b1ba220e40bb8b85197e041408b82410146330408791388007004401d8315004e000a008c339069a00446604041800e005400c8ec31982087465f8025097e329a018c00701a200c401ec18d002d00c60238031007a11f40208009194d01060cc8006807b011c003800f0332329a01ac047077206c40208106805b005429d803d006a0b943c987190059012e00780478cda001e05b80068067007c9b38046801b504c019400b8412085c0e7800b03fa0032024c6850d061af200cc01904b9011e06e80b4808b05cc05a404380de02d201fc0cd016900f63fb80b480771c1405a4039a92202d201bd467016900d623080b480674abc05a402f9dde02d2016d2810169007e6d880b480374edc05a4013817202d2008c0190d49002e00c820c800f004c00d80b50176002c02c80b5000e02ec544800b29461d8c8b2912900222bba005c3410676002a008c0b5000e02ec54480110c662bc45cf8ad6800f02d400f833f00b2007c0168209000e04d419f8054805b00b405a81cf049a00ca016c0b5067e016200fc01f15e2083c016800704b2059451b8675017d00b605a8653156a0cec02c401f816a0d8c33f83410a7200b4a238aef0c6a230419a80270c66041400e81d90c0202e400f80ab046d00b6108944715dd006e009831b005d004e0688cbd002602d400e851701722af4041801b005a33041a6870502e6000c31a8104805b02d4208853b0ca2194c11b8c5723b600b438a86750201004e05a8abd197a073c00d853b006a3304328824d0ca6096411b84630026315a01acec3157900ae04580b4802300643288253025208440eb863301de001c015801102ca04ea004c00f001208240034013822a004a019c33f250244ec3b0809a805f02d48ae8aec801b0034015c3c5000d003600680be805300a43a180a50389001e00c825d000d009610b86ee8043075c44b401981a2008418d8019044a08dc10d822303c62bc2010c21b00322af200fc48504aa05f200cc2250446006411b80b500e6330200cd4d70169004e8eb81390e26060c3ca9430801b08240b2800680172ad43298af080070c6c0014007801a001c00c936500b5001e0068013000e059c03480b3000a071c00b81cf041a499c11184a9079644440b59112800f0034002847d24ce10a43b781ff001607a4018801309523ac4003400d803e00f40df800d004244640c78f2c804305ec0b58f2a803f006408e801f009600c401f401f9af205ec76540198cea07f2009c0132096006410b801f209e0084824867500850086009904b0032) (q (ReplayFast.packedGroup 3 0x2a6c2e98ad6800b000c002907b0fda44ac006400580022bba001c0d1000e00040048003042e090434d800515de08dc01284bf15ad000e023800b0005003601b801c801300040688abd001200045789423013500261a0800115e1001602380d1000e00045788abd001e090456b8aef03de197c55a4003800e000c025803c8007001c00080b703322b5a000c0bb01a20004041801d005600b42fa861900060014653800d197e190410e810519820d3402240058026145c208853b002a007c01782e9092e124c2124001808e00c40688019042e01040248017001200140118ca70002144c00a8b230036530c0088b85020a) (ReplayFast.packedGroup 1 0xb701a2000455e800700020024002821d00060c6c00e803700661c242fa86f3004209dc0138a89020a08b4021803f0b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35784 : (runProg 6 (evenMask 217) (s35784,get4 s35784 0) p35784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u121 := (R u123 (R u122 (R u113 Z2921 113) 122) 123)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3986 u72 72),Z7259,(R u1 Z3 1)⟩,⟨(R (R Z1040 u83 83) u92 92),(R Z4827 u72 72),(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨Z1863,Z5579,Z1863,Z1863⟩,⟨Z2769,Z6272,Z2769,Z2769⟩⟩,⟨⟨Z154,Z4252,Z7531,Z154⟩,⟨(R (R Z1251 u72 72) u120 120),Z5212,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5701,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6516 u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z375 u16 16),Z4478,(R (R Z7722 u64 64) u92 92),(R Z375 u16 16)⟩,⟨(R u93 Z1490 93),Z5325,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3430,(R (R Z6807 u83 83) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4694 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5455,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6036,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,(R Z7057 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4015 u72 72),(R Z7322 u83 83),(R u65 Z29 65)⟩,⟨(R Z1116 u24 24),(R Z4848 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,Z5607,Z1940,Z1940⟩,⟨Z2831,Z6380,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z201 1),Z4302,(R (R (R Z7577 u24 24) u64 64) u83 83),(R u1 Z201 1)⟩,⟨(R Z1329 u58 58),Z5234,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R Z3235 u64 64),Z6570,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),Z4526,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5368,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2360 109),Z5850,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,(R Z6847 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4719 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R (R Z5490 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2555 113),(R Z6098 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3733,(R Z7103 u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4048 u72 72),Z7357,(R u65 Z62 65)⟩,⟨Z1140,(R Z4869 u72 72),Z1140,Z1140⟩,⟨Z1971,Z5645,Z1971,Z1971⟩,⟨(R u122 Z2991 122),(R Z6432 u83 83),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z283,Z4358,(R Z7619 u83 83),Z283⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨(R u44 Z2247 44),(R (R Z5749 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3314 u120 120),(R Z6628 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u76 Z539 76),Z4556,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1557 29),Z5403,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3566,Z6918,Z3566,Z3566⟩⟩,⟨⟨Z926,(R Z4784 u72 72),Z926,Z926⟩,⟨(R Z1814 u103 103),Z5514,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6150,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3793,(R Z7162 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4228,(R (R Z7501 u24 24) u92 92),(R u1 Z99 1)⟩,⟨Z1178,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1178,Z1178⟩,⟨(R u39 Z2001 39),Z5673,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u123 Z3045 123),(R Z6474 u24 24),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u39 Z315 39),Z4423,(R Z7663 u24 24),(R u39 Z315 39)⟩,⟨(R Z1438 u12 12),(R (R Z5299 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2300 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3341,Z6734,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4652,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1595 93),Z5432,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2482 u108 108),(R Z5988 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3614,(R Z6987 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z993,(R Z4806 u72 72),Z993,Z993⟩,⟨(R u44 Z1832 44),(R (R Z5547 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2677 u120 120),Z6214,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3868,(R Z7219 u83 83),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3994 u72 72),Z7278,(R u1 Z11 1)⟩,⟨(R u29 Z1050 29),(R Z4833 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1868 u108 108),(R (R Z5583 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2779,(R Z6352 u83 83),Z2779,Z2779⟩⟩,⟨⟨(R Z165 u12 12),Z4262,(R Z7538 u64 64),(R Z165 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5708,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3158,(R (R Z6532 u64 64) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z406,Z4492,Z7742,Z406⟩,⟨(R u93 Z1494 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5816,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,(R (R Z6817 u64 64) u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u80 Z755 80),Z4701,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6055 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3675,(R Z7084 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4027 u72 72),(R Z7327 u83 83),(R u65 Z34 65)⟩,⟨Z1125,(R Z4854 u72 72),Z1125,Z1125⟩,⟨Z1951,Z5618,Z1951,Z1951⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6400 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4314,(R (R Z7583 u83 83) u92 92),(R u65 Z227 65)⟩,⟨(R u122 Z1342 122),(R (R Z5243 u56 56) u120 120),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u44 Z2198 44),Z5735,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3293,Z6582,Z3293,Z3293⟩⟩,⟨⟨Z495,Z4534,Z495,Z495⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5376,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2382,Z5854,Z2382,Z2382⟩,⟨Z3503,Z6857,Z3503,Z3503⟩⟩,⟨⟨Z894,Z4732,Z894,Z894⟩,⟨Z1760,Z5496,Z1760,Z1760⟩,⟨Z2575,Z6115,Z2575,Z2575⟩,⟨Z3739,(R Z7118 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4198,(R Z7369 u64 64),(R u65 Z66 65)⟩,⟨Z1145,(R Z4875 u72 72),Z1145,Z1145⟩,⟨Z1975,(R (R Z5649 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z6448 u64 64) u83 83),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R Z296 u72 72),Z4374,(R (R Z7635 u24 24) u92 92),(R Z296 u72 72)⟩,⟨(R (R Z1407 u83 83) u92 92),Z5278,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u44 Z2254 44),Z5758,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3319,Z6660,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z544 76),Z4580,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1567 29),Z5409,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z5954,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3575,(R Z6948 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z932,(R Z4789 u72 72),Z932,Z932⟩,⟨(R u44 Z1820 44),Z5522,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2651 u56 56),Z6170,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3800,Z7178,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4234,(R Z7506 u24 24),(R u1 Z103 1)⟩,⟨Z1194,(R Z4903 u72 72),Z1194,Z1194⟩,⟨(R u39 Z2035 39),Z5678,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R Z6490 u24 24) u64 64),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z343,Z4442,(R (R Z7684 u24 24) u64 64),Z343⟩,⟨(R u29 Z1472 29),Z5304,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),Z5797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z6740,Z3357,Z3357⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4664,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5437,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),Z5996,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩,⟨⟨Z1003,(R Z4812 u72 72),Z1003,Z1003⟩,⟨(R u44 Z1836 44),(R (R Z5555 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2688 49),(R Z6232 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3876,(R Z7228 u24 24),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u72 72),(R Z7309 u92 92),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z4839 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5593,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2783 u120 120),(R Z6359 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z176 76),Z4274,(R Z7545 u64 64),(R u76 Z176 76)⟩,⟨(R u93 Z1286 93),Z5222,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z5714,Z2136,Z2136⟩,⟨(R Z3182 u64 64),Z6540,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4502,(R Z7775 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z5842,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3462,(R Z6825 u24 24),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4706,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1734,Z5472,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6062,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3684,Z7089,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4035 u56 56) u72 72) u120 120),(R Z7333 u24 24),(R u1 Z38 1)⟩,⟨Z1132,(R Z4858 u72 72),Z1132,Z1132⟩,⟨Z1957,Z5624,Z1957,Z1957⟩,⟨(R u122 Z2983 122),(R (R Z6408 u83 83) u92 92),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z247,Z4330,(R Z7593 u83 83),Z247⟩,⟨(R u122 Z1352 122),Z5252,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u123 Z2231 123),(R (R Z5739 u56 56) u120 120),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3300,(R Z6598 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z505,(R (R Z4539 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1531 93),Z5381,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,(R Z6889 u24 24),Z3528,Z3528⟩⟩,⟨⟨Z906,(R Z4772 u72 72),Z906,Z906⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6126 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3759,(R (R Z7127 u64 64) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4207,(R Z7394 u64 64),(R u65 Z70 65)⟩,⟨Z1160,(R Z4887 u72 72),Z1160,Z1160⟩,⟨(R u39 Z1984 39),Z5654,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u123 Z3031 123),(R Z6454 u24 24),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z300,Z4397,(R (R (R Z7642 u24 24) u64 64) u92 92),Z300⟩,⟨Z1418,Z5282,Z1418,Z1418⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5769,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3325,Z6676,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z548 76),Z4603,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1581 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5964,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3586,(R (R Z6959 u24 24) u83 83),Z3586,Z3586⟩⟩,⟨⟨Z953,(R (R (R Z4795 u56 56) u72 72) u120 120),Z953,Z953⟩,⟨Z1824,(R (R Z5528 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2662,(R Z6186 u24 24),Z2662,Z2662⟩,⟨Z3823,(R Z7203 u24 24),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4240 u56 56) u120 120),(R Z7513 u92 92),(R u65 Z118 65)⟩,⟨Z1198,Z5198,Z1198,Z1198⟩,⟨Z2043,Z5691,Z2043,Z2043⟩,⟨(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z6498 u92 92),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4452,(R Z7693 u92 92),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5802,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,(R Z6778 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u14 Z688 14),Z4676,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u80 Z1640 80),Z5442,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2505 49),Z6008,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7015 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1027,(R Z4817 u72 72),Z1027,Z1027⟩,⟨Z1847,Z5569,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z6244 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3880,(R Z7238 u92 92),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4011 u72 72),Z7314,(R u65 Z25 65)⟩,⟨Z1095,(R Z4844 u72 72),Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z5598,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z6368,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z187 76),Z4286,(R (R Z7568 u24 24) u83 83),(R u76 Z187 76)⟩,⟨Z1309,Z5230,Z1309,Z1309⟩,⟨(R u122 Z2170 122),Z5720,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3208,Z6552,Z3208,Z3208⟩⟩,⟨⟨(R u14 Z465 14),Z4514,(R Z7807 u64 64),(R u14 Z465 14)⟩,⟨(R u29 Z1502 29),Z5358,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5846,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3467,(R (R Z6838 u64 64) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4714 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,(R (R Z5477 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2551 113),Z6072,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3726,(R Z7097 u83 83),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4043 u72 72),(R Z7343 u92 92),(R u1 Z42 1)⟩,⟨Z1136,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1136,Z1136⟩,⟨Z1964,(R (R Z5639 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u122 Z2987 122),(R Z6416 u83 83),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R u14 Z262 14),Z4346,(R (R Z7604 u64 64) u83 83),(R u14 Z262 14)⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨(R Z2237 u108 108),Z5745,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3309,Z6610,Z3309,Z3309⟩⟩,⟨⟨Z531,Z4548,Z531,Z531⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3540,(R Z6904 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z921,(R (R (R Z4780 u56 56) u72 72) u120 120),Z921,Z921⟩,⟨Z1800,(R (R Z5505 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6136,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3764,Z7139,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4219,(R Z7492 u83 83),(R u1 Z89 1)⟩,⟨Z1167,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1167,Z1167⟩,⟨(R u39 Z1993 39),(R (R Z5668 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u123 Z3035 123),(R Z6462 u24 24),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z308,(R (R Z4408 u56 56) u120 120),(R Z7654 u24 24),Z308⟩,⟨Z1426,Z5295,Z1426,Z1426⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5776,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3333,(R Z6718 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z555,Z4614,Z555,Z555⟩,⟨(R u93 Z1591 93),Z5424,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,(R Z5980 u83 83),Z2475,Z2475⟩,⟨Z3594,(R Z6974 u24 24),Z3594,Z3594⟩⟩,⟨⟨Z962,(R Z4800 u72 72),Z962,Z962⟩,⟨Z1828,Z5533,Z1828,Z1828⟩,⟨Z2670,Z6196,Z2670,Z2670⟩,⟨Z3854,Z7209,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4247,Z7522,(R Z139 u83 83)⟩,⟨Z1229,Z5205,Z1229,Z1229⟩,⟨(R (R Z2077 u103 103) u120 120),Z5697,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u122 Z3089 122),(R Z6504 u92 92),(R u122 Z3089 122),(R u122 Z3089 122)⟩⟩,⟨⟨Z357,Z4462,(R (R Z7704 u64 64) u92 92),Z357⟩,⟨(R u93 Z1486 93),Z5315,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5808,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,Z6798,Z3417,Z3417⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4686,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u80 Z1652 80),(R (R Z5450 u56 56) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2510 113),(R Z6026 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,Z7045,Z3641,Z3641⟩⟩,⟨⟨(R (R Z1036 u83 83) u92 92),(R Z4823 u72 72),(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨Z1854,Z5575,Z1854,Z1854⟩,⟨(R Z2757 u56 56),(R Z6252 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3885,(R (R Z7247 u64 64) u92 92),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3988 u72 72),(R Z7264 u64 64),(R u1 Z5 1)⟩,⟨(R Z1041 u92 92),(R Z4828 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1865 u108 108),Z5580,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2770,Z6274,Z2770,Z2770⟩⟩,⟨⟨(R Z162 u12 12),Z4254,Z7533,(R Z162 u12 12)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5213,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5702 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6520 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4486,Z7733,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),Z5326,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,(R Z6809 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4695 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5457,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6046,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R Z7067 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4016 u72 72),(R Z7323 u83 83),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),(R Z4849 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z5614,Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u120 120),Z6382,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4306,(R (R Z7579 u83 83) u92 92),(R u1 Z207 1)⟩,⟨(R Z1330 u58 58),Z5236,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u44 Z2191 44),Z5732,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u123 Z3242 123),Z6572,(R u123 Z3242 123),(R u123 Z3242 123)⟩⟩,⟨⟨(R Z483 u12 12),Z4530,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1507 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z5851,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,Z6848,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4724,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5491,Z1755,Z1755⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6100 u64 64),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3735,(R (R Z7107 u24 24) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4190,(R Z7361 u64 64),(R u65 Z63 65)⟩,⟨Z1142,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1142,Z1142⟩,⟨Z1972,Z5646,Z1972,Z1972⟩,⟨(R u122 Z2992 122),(R Z6434 u83 83),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z292,Z4362,(R (R Z7622 u64 64) u83 83),Z292⟩,⟨(R Z1382 u59 59),Z5271,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u44 Z2248 44),Z5752,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3315 u120 120),Z6654,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u76 Z541 76),Z4561,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1564 29),Z5406,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3569,(R Z6920 u24 24),Z3569,Z3569⟩⟩,⟨⟨Z927,(R Z4785 u72 72),Z927,Z927⟩,⟨Z1815,Z5515,Z1815,Z1815⟩,⟨Z2628,Z6152,Z2628,Z2628⟩,⟨Z3794,Z7174,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4230,(R Z7502 u24 24),(R u1 Z100 1)⟩,⟨Z1182,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1182,Z1182⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨(R u123 (R Z3046 u121 121) 123),(R Z6476 u24 24),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R u39 Z320 39),Z4426,(R (R Z7666 u24 24) u64 64),(R u39 Z320 39)⟩,⟨(R Z1439 u12 12),Z5300,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2306 45),Z5786,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R Z6735 u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z593 76),Z4656,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z5990,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3615,(R (R Z6991 u64 64) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z997,(R (R (R Z4809 u56 56) u72 72) u120 120),Z997,Z997⟩,⟨(R u44 Z1833 44),Z5548,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2679 u120 120),Z6216,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3873,(R Z7221 u83 83),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3995 u72 72),(R Z7282 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),Z5587,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,(R Z6354 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R Z166 u12 12),Z4266,Z7540,(R Z166 u12 12)⟩,⟨(R u29 Z1266 29),Z5219,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),Z5710,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3179 u58 58) u64 64),Z6534,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4494,(R Z7747 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5337,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5838,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,(R (R Z6818 u24 24) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z758 80),Z4702,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6056 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3679,Z7085,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u72 72),(R Z7328 u83 83),Z35⟩,⟨Z1127,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1127,Z1127⟩,⟨Z1953,Z5620,Z1953,Z1953⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6402 u24 24) u83 83),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4318,(R (R (R Z7587 u64 64) u83 83) u92 92),(R u65 Z232 65)⟩,⟨(R u122 Z1343 122),Z5246,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R Z2215 u59 59),Z5736,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3294,Z6584,Z3294,Z3294⟩⟩,⟨⟨(R u76 Z499 76),Z4535,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1527 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5856,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R Z6862 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z900,(R Z4768 u72 72),Z900,Z900⟩,⟨Z1761,Z5498,Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R Z6118 u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3741,(R Z7120 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,(R Z7376 u64 64),(R u65 Z67 65)⟩,⟨Z1146,(R Z4884 u72 72),Z1146,Z1146⟩,⟨Z1976,Z5650,Z1976,Z1976⟩,⟨(R u122 (R Z2996 u121 121) 122),(R (R Z6450 u24 24) u92 92),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4378,(R (R Z7637 u24 24) u92 92),(R (R Z297 u72 72) u78 78)⟩,⟨Z1414,Z5279,Z1414,Z1414⟩,⟨(R u44 Z2256 44),Z5759,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3320,(R Z6670 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z545 76),Z4584,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1568 29),Z5410,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z5956,Z2435,Z2435⟩,⟨Z3581,Z6950,Z3581,Z3581⟩⟩,⟨⟨Z933,(R Z4790 u72 72),Z933,Z933⟩,⟨Z1821,Z5525,Z1821,Z1821⟩,⟨Z2652,Z6172,Z2652,Z2652⟩,⟨Z3811,Z7182,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4236,(R Z7507 u24 24),(R u1 Z104 1)⟩,⟨(R Z1195 u83 83),Z5194,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u39 Z2037 39),Z5688,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R (R Z6492 u24 24) u64 64),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R Z347 u72 72),Z4446,(R Z7688 u92 92),(R Z347 u72 72)⟩,⟨(R u29 Z1473 29),Z5306,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z6742,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4666,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5438,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2495 49),Z5998,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3619,Z7001,Z3619,Z3619⟩⟩,⟨⟨Z1004,(R Z4814 u72 72),Z1004,Z1004⟩,⟨Z1837,Z5556,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6238,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3877,(R Z7229 u24 24),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4007 u72 72),Z7310,(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R Z4840 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z5594 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u120 120),(R Z6360 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z181 76),Z4276,Z7552,(R u76 Z181 76)⟩,⟨(R u93 Z1292 93),Z5224,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2140 44),Z5715,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 Z3195 122),Z6546,(R u122 Z3195 122),(R u122 Z3195 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4506,(R Z7786 u64 64),(R u65 Z452 65)⟩,⟨(R u93 Z1499 93),Z5350,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5843 u56 56) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3463,(R (R Z6828 u24 24) u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z813 80),Z4708,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1735,Z5474,Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6064,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3688,Z7091,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z7335 u24 24),(R u1 Z39 1)⟩,⟨Z1133,(R Z4859 u72 72),Z1133,Z1133⟩,⟨Z1960,(R (R Z5634 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u122 Z2984 122),(R Z6410 u83 83),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u14 Z249 14),Z4334,(R (R Z7596 u64 64) u83 83),(R u14 Z249 14)⟩,⟨(R u122 Z1353 122),Z5253,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u123 Z2232 123),Z5740,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3302,(R Z6600 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4540 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1533 93),Z5385,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5861,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3531,(R Z6890 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z907,(R Z4774 u72 72),Z907,Z907⟩,⟨(R u39 Z1770 39),Z5502,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),(R Z6128 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3761,Z7129,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R (R Z7489 u24 24) u83 83),(R u65 Z71 65)⟩,⟨Z1161,(R Z4888 u72 72),Z1161,Z1161⟩,⟨(R u39 Z1987 39),Z5656,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u123 Z3032 123),(R Z6456 u24 24),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z302,Z4402,(R Z7643 u24 24),Z302⟩,⟨Z1420,Z5284,Z1420,Z1420⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5771,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3327,(R Z6688 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z550,Z4604,Z550,Z550⟩,⟨(R u93 Z1582 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,Z5974,Z2469,Z2469⟩,⟨Z3587,(R Z6961 u83 83),Z3587,Z3587⟩⟩,⟨⟨Z957,(R Z4796 u72 72),Z957,Z957⟩,⟨Z1825,Z5529,Z1825,Z1825⟩,⟨Z2664,(R Z6187 u24 24),Z2664,Z2664⟩,⟨Z3830,(R Z7204 u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4243,(R Z7514 u92 92),(R u65 Z125 65)⟩,⟨(R Z1199 u83 83),Z5201,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2045,Z5692,Z2045,Z2045⟩,⟨(R u123 (R u122 Z3079 122) 123),(R Z6500 u92 92),(R u123 (R u122 Z3079 122) 123),(R u123 (R u122 Z3079 122) 123)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4454 u56 56) u120 120),(R (R Z7696 u64 64) u92 92),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5310,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2319 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,(R Z6793 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4679 u56 56) u120 120),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u80 Z1642 80),Z5444,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2506 113),Z6010,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,Z7039,Z3635,Z3635⟩⟩,⟨⟨Z1028,(R Z4819 u72 72),Z1028,Z1028⟩,⟨Z1848,Z5570,Z1848,Z1848⟩,⟨Z2731,(R Z6246 u24 24),Z2731,Z2731⟩,⟨Z3881,(R Z7240 u92 92),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u72 72),(R Z7319 u64 64),(R u65 Z26 65)⟩,⟨Z1101,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1101,Z1101⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R u39 Z2803 39),Z6370,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z190 u72 72),Z4294,(R (R Z7569 u24 24) u83 83),(R Z190 u72 72)⟩,⟨Z1310,(R (R Z5231 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u122 Z2179 122),(R (R Z5721 u56 56) u120 120),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3211,Z6556,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z466 14),Z4518,(R Z7811 u64 64),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5359 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2356 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3488,Z6839,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4715 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5478,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z6080,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3729,(R Z7098 u83 83),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4044 u72 72),(R Z7347 u92 92),(R u1 Z43 1)⟩,⟨Z1137,(R Z4865 u72 72),Z1137,Z1137⟩,⟨Z1966,Z5642,Z1966,Z1966⟩,⟨(R u122 Z2988 122),(R Z6426 u83 83),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z263,Z4350,(R Z7606 u83 83),Z263⟩,⟨Z1366,Z5261,Z1366,Z1366⟩,⟨(R u44 Z2243 44),Z5746,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3311 u120 120),Z6612,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4550,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1554 29),Z5397,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5866,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3542,(R Z6905 u24 24),Z3542,Z3542⟩⟩,⟨⟨Z922,(R Z4781 u72 72),Z922,Z922⟩,⟨Z1801,Z5506,Z1801,Z1801⟩,⟨(R u113 Z2604 113),Z6138,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3767,Z7146,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4220,(R Z7493 u83 83),(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),(R Z4895 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1996 39),Z5669,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u123 Z3042 123),(R Z6464 u24 24),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨(R u39 Z309 39),Z4414,(R (R Z7659 u24 24) u64 64),(R u39 Z309 39)⟩,⟨Z1428,Z5296,Z1428,Z1428⟩,⟨(R u45 Z2297 45),Z5777,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R Z6719 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z556,Z4616,Z556,Z556⟩,⟨(R u93 Z1592 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2476 80),(R Z5982 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3595,(R (R Z6981 u24 24) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z989,(R Z4802 u72 72),Z989,Z989⟩,⟨(R u44 Z1829 44),Z5535,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2674,Z6200,Z2674,Z2674⟩,⟨Z3860,(R (R Z7216 u83 83) u92 92),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,Z4248,Z7523,Z141⟩,⟨Z1232,Z5207,Z1232,Z1232⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5698 u56 56) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3105,(R Z6510 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z360,Z4466,(R Z7706 u92 92),Z360⟩,⟨(R u93 Z1487 93),Z5316,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5809,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,Z6800,Z3422,Z3422⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4688,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1654 u92 92),Z5451,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2511 113),(R Z6028 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,Z7054,Z3642,Z3642⟩⟩,⟨⟨(R (R Z1037 u83 83) u92 92),(R Z4824 u72 72),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1856,Z5576,Z1856,Z1856⟩,⟨(R Z2758 u56 56),Z6256,(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3886,Z7251,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3990 u72 72),Z7266,(R u1 Z9 1)⟩,⟨Z1042,(R Z4829 u72 72),Z1042,Z1042⟩,⟨(R Z1866 u108 108),(R (R Z5581 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2777,(R Z6292 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z163 u12 12),Z4258,Z7534,(R Z163 u12 12)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5216,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z5703 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6530 u64 64) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4490,Z7735,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),Z5328,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5814,Z2329,Z2329⟩,⟨Z3452,(R Z6810 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4696 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5460 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u113 Z2521 113) u121 121),(R Z6052 u83 83),(R (R u113 Z2521 113) u121 121),(R (R u113 Z2521 113) u121 121)⟩,⟨Z3671,(R Z7082 u83 83),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4022 u72 72),(R Z7324 u83 83),(R u65 Z31 65)⟩,⟨Z1122,(R Z4850 u72 72),Z1122,Z1122⟩,⟨Z1946,Z5615,Z1946,Z1946⟩,⟨(R Z2835 u120 120),Z6386,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4308,(R (R Z7580 u83 83) u92 92),(R u65 Z221 65)⟩,⟨(R Z1332 u58 58),Z5241,(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨(R u44 Z2193 44),Z5733,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3261,Z6578,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z488 76),Z4531,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5373,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),Z5852,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,Z6850,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4728,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5492,Z1756,Z1756⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6104,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3737,(R Z7110 u24 24),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4192,Z7364,(R u65 Z64 65)⟩,⟨Z1143,(R Z4873 u72 72),Z1143,Z1143⟩,⟨Z1973,(R (R Z5647 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6436 u83 83),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4366,(R (R Z7633 u24 24) u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1383 u59 59),(R (R Z5273 u56 56) u120 120),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u44 Z2250 44),Z5754,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3316 u120 120),Z6655,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u76 Z542 76),Z4565,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1565 29),Z5407,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3572,(R Z6946 u83 83),Z3572,Z3572⟩⟩,⟨⟨Z930,(R Z4786 u72 72),Z930,Z930⟩,⟨(R Z1817 u103 103),Z5516,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2649 u56 56),(R Z6166 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3797,(R Z7175 u83 83),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4231,(R Z7503 u24 24),(R u1 Z101 1)⟩,⟨Z1183,(R Z4901 u72 72),Z1183,Z1183⟩,⟨(R u39 Z2032 39),(R (R Z5676 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z6478 u24 24),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z321,Z4427,(R (R Z7677 u24 24) u64 64),Z321⟩,⟨(R u29 Z1468 29),Z5302,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5787,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3352,(R Z6736 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4659 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5434,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2491 49),Z5992,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3616,Z6992,Z3616,Z3616⟩⟩,⟨⟨Z998,(R Z4810 u72 72),Z998,Z998⟩,⟨Z1834,Z5550,Z1834,Z1834⟩,⟨(R Z2680 u120 120),Z6220,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3874,(R Z7222 u83 83),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3998 u72 72),(R Z7307 u83 83),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R Z4835 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z5588,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2781 u120 120),(R Z6356 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z167 u12 12),Z4269,Z7541,(R Z167 u12 12)⟩,⟨(R u29 Z1267 29),Z5220,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z5711,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3180 u58 58) u64 64),Z6536,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R Z7758 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),Z5339,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5839 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3458,(R Z6821 u24 24),Z3458,Z3458⟩⟩,⟨⟨Z776,Z4703,Z776,Z776⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z6058 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3680,Z7086,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4032 u72 72),(R (R Z7331 u64 64) u83 83),(R u1 Z36 1)⟩,⟨Z1128,(R Z4856 u72 72),Z1128,Z1128⟩,⟨Z1954,(R (R Z5621 u56 56) u120 120),Z1954,Z1954⟩,⟨(R Z2839 u103 103),(R (R Z6404 u24 24) u83 83),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4322,(R Z7591 u83 83),(R u65 Z233 65)⟩,⟨Z1350,Z5247,Z1350,Z1350⟩,⟨(R u123 Z2229 123),Z5737,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3296,Z6586,Z3296,Z3296⟩⟩,⟨⟨(R u76 Z500 76),Z4536,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1528 93),Z5379,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5857 u56 56) u120 120),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3506,(R Z6873 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z901,(R Z4769 u72 72),Z901,Z901⟩,⟨Z1762,(R (R Z5499 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R Z6122 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3756,(R Z7122 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,Z7383,(R u65 Z68 65)⟩,⟨Z1147,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1147,Z1147⟩,⟨(R u39 Z1980 39),Z5652,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R Z6451 u24 24) u92 92),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R Z298 u78 78),Z4386,(R (R Z7638 u24 24) u92 92),(R Z298 u78 78)⟩,⟨Z1415,Z5280,Z1415,Z1415⟩,⟨(R u44 Z2259 44),Z5760,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3323,(R Z6672 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z546 76),Z4601,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1569 29),Z5411,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 Z2440 44),Z5958,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3582,Z6951,Z3582,Z3582⟩⟩,⟨⟨Z934,(R Z4792 u72 72),Z934,Z934⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R Z2653 u56 56),(R Z6182 u83 83),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3813,(R Z7187 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4238 u56 56) u120 120),(R (R Z7511 u24 24) u64 64),(R u65 Z115 65)⟩,⟨(R Z1196 u83 83),Z5196,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u39 Z2039 39),(R (R Z5689 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3052,(R Z6494 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4448,(R Z7689 u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z5799,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,(R Z6766 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4668,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5439 u56 56) u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6000,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3620,Z7003,Z3620,Z3620⟩⟩,⟨⟨Z1005,(R Z4815 u72 72),Z1005,Z1005⟩,⟨(R u44 Z1838 44),Z5567,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),Z6240,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3878,(R Z7230 u24 24),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4009 u72 72),Z7311,(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R Z4842 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z5596,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z6364,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z182 76),Z4278,(R Z7556 u64 64),(R u76 Z182 76)⟩,⟨(R Z1304 u121 121),Z5225,(R Z1304 u121 121),(R Z1304 u121 121)⟩,⟨Z2145,Z5716,Z2145,Z2145⟩,⟨(R u122 Z3197 122),Z6548,(R u122 Z3197 122),(R u122 Z3197 122)⟩⟩,⟨⟨Z455,Z4508,Z7803,Z455⟩,⟨Z1500,Z5353,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5844,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,(R Z6831 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4710 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1736,Z5475,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6068,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3719,(R (R Z7095 u24 24) u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4039 u72 72),(R Z7337 u24 24),(R u1 Z40 1)⟩,⟨Z1134,(R Z4861 u72 72),Z1134,Z1134⟩,⟨Z1962,Z5635,Z1962,Z1962⟩,⟨(R u122 Z2985 122),(R Z6412 u83 83),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u14 Z258 14),Z4336,(R Z7597 u83 83),(R u14 Z258 14)⟩,⟨(R Z1354 u92 92),(R (R Z5254 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2233,(R (R Z5743 u56 56) u120 120),Z2233,Z2233⟩,⟨Z3303,Z6606,Z3303,Z3303⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u93 Z1535 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R (R Z5863 u56 56) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3536,Z6893,Z3536,Z3536⟩⟩,⟨⟨Z908,(R Z4775 u72 72),Z908,Z908⟩,⟨Z1789,(R (R Z5503 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z6130,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3762,Z7131,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z87,Z4214,(R (R Z7490 u83 83) u92 92),Z87⟩,⟨Z1165,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1165,Z1165⟩,⟨(R u39 Z1989 39),Z5658,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u123 Z3033 123),(R Z6458 u24 24),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨Z303,Z4404,(R Z7644 u24 24),Z303⟩,⟨Z1422,Z5292,Z1422,Z1422⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5772,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3328,(R Z6700 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z551,(R (R Z4606 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1583 93),Z5415,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2470 80),Z5976,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3589,(R Z6963 u83 83),Z3589,Z3589⟩⟩,⟨⟨Z959,(R Z4797 u72 72),Z959,Z959⟩,⟨(R u44 Z1826 44),Z5531,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2668,(R Z6190 u92 92),Z2668,Z2668⟩,⟨Z3833,Z7206,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4244,(R Z7516 u92 92),(R u65 Z127 65)⟩,⟨(R Z1200 u83 83),Z5203,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2048,Z5693,Z2048,Z2048⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z6502 u92 92),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4455 u56 56) u120 120),(R Z7699 u92 92),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),Z5311,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5806,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3397,(R Z6794 u24 24),Z3397,Z3397⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4680 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1646 80),Z5447,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R Z7041 u24 24),Z3637,Z3637⟩⟩,⟨⟨Z1031,(R Z4821 u72 72),Z1031,Z1031⟩,⟨Z1850,Z5571,Z1850,Z1850⟩,⟨Z2734,(R Z6248 u24 24),Z2734,Z2734⟩,⟨Z3882,(R Z7242 u92 92),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4013 u72 72),(R (R Z7320 u24 24) u83 83),(R u65 Z27 65)⟩,⟨Z1102,(R Z4846 u72 72),Z1102,Z1102⟩,⟨Z1936,(R (R Z5604 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u39 Z2807 39),Z6372,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z194,Z4296,(R (R Z7570 u24 24) u83 83),Z194⟩,⟨Z1315,Z5232,Z1315,Z1315⟩,⟨(R u122 Z2182 122),Z5722,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z6566 u64 64),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4519,(R Z7814 u64 64),(R u14 Z476 14)⟩,⟨(R u29 Z1504 29),Z5362,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3489,Z6840,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4716 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,Z5480,Z1751,Z1751⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6082,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3730,(R Z7099 u83 83),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u72 72),(R (R Z7352 u64 64) u92 92),(R u1 Z44 1)⟩,⟨Z1138,(R Z4866 u72 72),Z1138,Z1138⟩,⟨Z1967,(R (R Z5643 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u122 Z2989 122),(R Z6428 u83 83),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4354 u56 56) u120 120),(R Z7608 u83 83),(R u14 Z267 14)⟩,⟨Z1368,(R (R Z5264 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2244 44),(R (R Z5747 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3312 u120 120),Z6616,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),Z4551,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z5399 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5867,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3563,(R Z6906 u92 92),Z3563,Z3563⟩⟩,⟨⟨Z923,(R Z4782 u72 72),Z923,Z923⟩,⟨(R Z1812 u103 103),Z5507,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6146,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3769,Z7147,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4226,(R Z7495 u83 83),(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),(R Z4896 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1998 39),Z5670,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u123 Z3043 123),(R Z6470 u24 24),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨(R u39 Z310 39),Z4418,(R Z7661 u24 24),(R u39 Z310 39)⟩,⟨Z1431,Z5297,Z1431,Z1431⟩,⟨(R u45 Z2298 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R Z6720 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z557,Z4618,Z557,Z557⟩,⟨(R u93 Z1593 93),Z5428,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2477 80),(R Z5984 u24 24),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3596,(R Z6982 u92 92),Z3596,Z3596⟩⟩,⟨⟨Z991,(R Z4803 u72 72),Z991,Z991⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R Z2675 u120 120),Z6204,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3861,(R Z7217 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z147,Z4250,Z7525,Z147⟩,⟨Z1238,Z5208,Z1238,Z1238⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5699,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6512 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z366,Z4467,(R Z7707 u92 92),Z366⟩,⟨(R u93 Z1488 93),Z5318,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5810,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3424,(R Z6805 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4692,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5452,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6030,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,(R Z7055 u83 83),Z3644,Z3644⟩⟩,⟨⟨(R Z1038 u83 83),(R Z4825 u72 72),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1857,(R (R Z5577 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2760 u56 56),Z6260,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨(R Z3982 u72 72),Z7252,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3991 u72 72),(R Z7271 u64 64),(R u1 Z10 1)⟩,⟨(R u29 Z1044 29),(R Z4831 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,(R (R Z5582 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2778,(R Z6350 u83 83),Z2778,Z2778⟩⟩,⟨⟨Z164,Z4260,Z7535,Z164⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨(R u45 Z2095 45),(R (R Z5704 u56 56) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6531 u64 64) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4491,(R Z7740 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z5335,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5815,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,(R Z6812 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4700,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z6054 u24 24),Z2522,Z2522⟩,⟨Z3672,(R Z7083 u24 24),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4023 u72 72),(R Z7326 u83 83),(R u65 Z32 65)⟩,⟨Z1124,(R Z4852 u72 72),Z1124,Z1124⟩,⟨Z1948,Z5616,Z1948,Z1948⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6398 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4310,(R (R Z7582 u83 83) u92 92),(R u65 Z226 65)⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨(R u44 Z2196 44),(R (R Z5734 u56 56) u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3291,Z6580,Z3291,Z3291⟩⟩,⟨⟨(R u76 Z489 76),Z4533,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1509 29),Z5375,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2381 u78 78),(R (R Z5853 u56 56) u120 120),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3500,(R Z6855 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z883,Z4730,Z883,Z883⟩,⟨Z1759,(R (R Z5495 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6114,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3738,(R (R Z7117 u24 24) u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4194,Z7365,(R u65 Z65 65)⟩,⟨Z1144,(R Z4874 u72 72),Z1144,Z1144⟩,⟨Z1974,(R (R Z5648 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z6446 u64 64) u83 83),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4370,(R (R Z7634 u24 24) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R u123 Z1402 123),Z5274,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u44 Z2253 44),Z5755,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3317,Z6656,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4576 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1566 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z5935,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3574,(R Z6947 u24 24),Z3574,Z3574⟩⟩,⟨⟨Z931,(R Z4787 u72 72),Z931,Z931⟩,⟨Z1818,(R (R Z5517 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2650 u56 56),(R Z6168 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3799,(R Z7176 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4232,(R Z7504 u24 24),(R u1 Z102 1)⟩,⟨Z1184,(R Z4902 u72 72),Z1184,Z1184⟩,⟨(R u39 Z2034 39),Z5677,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z6480 u24 24),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z340,Z4434,(R (R Z7681 u24 24) u64 64),Z340⟩,⟨(R u29 Z1470 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z5788,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,(R Z6737 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4660 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5436,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z5994,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3617,Z6993,Z3617,Z3617⟩⟩,⟨⟨Z999,(R Z4811 u72 72),Z999,Z999⟩,⟨(R u44 Z1835 44),Z5554,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R Z6230 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3875,(R (R Z7227 u24 24) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u72 72),(R Z7308 u24 24),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z4837 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5589,Z1871,Z1871⟩,⟨(R Z2782 u120 120),(R Z6358 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z175 76),Z4270,Z7542,(R u76 Z175 76)⟩,⟨(R u93 Z1281 93),Z5221,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u121 121),(R (R Z5713 u56 56) u120 120),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z3181 u58 58) u64 64),Z6538,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4498 u56 56) u120 120),Z7770,(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),Z5347,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5841,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z6823 u24 24),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4704,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6060 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3682,Z7087,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4034 u56 56) u72 72) u120 120),(R (R Z7332 u24 24) u92 92),(R u1 Z37 1)⟩,⟨Z1131,(R Z4857 u72 72),Z1131,Z1131⟩,⟨Z1956,Z5622,Z1956,Z1956⟩,⟨(R (R Z2916 u58 58) u59 59),(R (R Z6406 u83 83) u92 92),(R (R Z2916 u58 58) u59 59),(R (R Z2916 u58 58) u59 59)⟩⟩,⟨⟨Z244,Z4326,(R Z7592 u83 83),Z244⟩,⟨(R u122 Z1351 122),Z5248,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨Z3297,Z6588,Z3297,Z3297⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4538 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1530 93),Z5380,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3527,Z6887,Z3527,Z3527⟩⟩,⟨⟨Z904,(R Z4770 u72 72),Z904,Z904⟩,⟨Z1763,Z5500,Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R Z6124 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3758,(R Z7124 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R Z7387 u64 64),(R u65 Z69 65)⟩,⟨Z1148,(R Z4886 u72 72),Z1148,Z1148⟩,⟨(R u39 Z1983 39),Z5653,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u123 Z3030 123),(R (R Z6452 u24 24) u92 92),(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4394,(R (R Z7639 u24 24) u92 92),(R (R Z299 u72 72) u78 78)⟩,⟨Z1417,(R (R Z5281 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u44 Z2263 44),Z5768,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3324,Z6674,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z547 76),Z4602,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1580 93),(R (R Z5412 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 Z2446 44),Z5960,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3585,Z6953,Z3585,Z3585⟩⟩,⟨⟨Z941,(R Z4794 u72 72),Z941,Z941⟩,⟨(R u44 Z1823 44),Z5527,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2654 u56 56),(R Z6184 u83 83),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3817,(R Z7202 u83 83),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4239 u56 56) u120 120),(R Z7512 u92 92),(R u65 Z116 65)⟩,⟨(R Z1197 u83 83),Z5197,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2041,Z5690,Z2041,Z2041⟩,⟨(R u44 Z3072 44),(R Z6496 u92 92),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4450,(R Z7692 u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1476 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z5801,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3382,Z6770,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4670,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5441,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2498 49),Z6006,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3632,Z7010,Z3632,Z3632⟩⟩,⟨⟨Z1009,(R Z4816 u72 72),Z1009,Z1009⟩,⟨Z1845,(R (R Z5568 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R Z6242 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3879,(R Z7232 u24 24),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4010 u72 72),Z7312,(R u65 Z24 65)⟩,⟨Z1091,(R Z4843 u72 72),Z1091,Z1091⟩,⟨(R u109 Z1917 109),Z5597,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2786 u120 120),Z6366,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z183,Z4280,(R (R (R Z7567 u24 24) u83 83) u92 92),Z183⟩,⟨Z1307,Z5229,Z1307,Z1307⟩,⟨(R u44 Z2151 44),Z5718,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u122 Z3201 122),Z6550,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z459,Z4510,Z7804,Z459⟩,⟨(R u29 Z1501 29),Z5354,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5845,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3465,(R Z6833 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4711 u56 56) u120 120),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6070,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3725,(R (R Z7096 u83 83) u92 92),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u72 72),(R (R Z7342 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z1135,(R Z4862 u72 72),Z1135,Z1135⟩,⟨Z1963,Z5638,Z1963,Z1963⟩,⟨(R u122 Z2986 122),(R Z6414 u83 83),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R u14 Z261 14),Z4342,(R Z7599 u83 83),(R u14 Z261 14)⟩,⟨Z1360,Z5255,Z1360,Z1360⟩,⟨(R u123 Z2235 123),Z5744,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3306,Z6608,Z3306,Z3306⟩⟩,⟨⟨Z524,Z4547,Z524,Z524⟩,⟨(R Z1552 u78 78),Z5387,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2395 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3538,Z6903,Z3538,Z3538⟩⟩,⟨⟨Z920,(R Z4777 u72 72),Z920,Z920⟩,⟨Z1799,(R (R Z5504 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6132,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,Z7137,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4215,(R Z7491 u83 83),Z88⟩,⟨Z1166,(R Z4891 u72 72),Z1166,Z1166⟩,⟨(R u39 Z1990 39),(R (R Z5659 u56 56) u120 120),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u123 Z3034 123),(R Z6460 u24 24),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z305,(R (R Z4406 u56 56) u120 120),(R Z7652 u24 24),Z305⟩,⟨Z1424,(R (R Z5294 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5773,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3331,Z6717,Z3331,Z3331⟩⟩,⟨⟨Z554,(R (R Z4608 u56 56) u120 120),Z554,Z554⟩,⟨(R u93 Z1590 93),Z5416,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2471 80),(R Z5978 u83 83),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3591,(R (R Z6971 u24 24) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z960,(R Z4798 u72 72),Z960,Z960⟩,⟨(R u44 Z1827 44),Z5532,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2669,(R Z6192 u92 92),Z2669,Z2669⟩,⟨Z3837,Z7207,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4246,(R (R Z7521 u64 64) u92 92),(R u65 Z129 65)⟩,⟨Z1228,(R (R Z5204 u56 56) u120 120),Z1228,Z1228⟩,⟨Z2067,(R (R Z5694 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u123 Z3083 123),(R Z6503 u92 92),(R u123 Z3083 123),(R u123 Z3083 123)⟩⟩,⟨⟨Z354,Z4458,(R Z7700 u92 92),Z354⟩,⟨(R u93 Z1485 93),Z5314,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3413,(R Z6795 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4684,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u80 Z1648 80),Z5449,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2509 113),Z6016,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R Z7042 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z1034,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1034,Z1034⟩,⟨Z1851,(R (R Z5573 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2754,(R Z6250 u92 92),Z2754,Z2754⟩,⟨Z3884,(R Z7243 u92 92),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4014 u72 72),(R (R Z7321 u83 83) u92 92),(R u65 Z28 65)⟩,⟨Z1114,(R Z4847 u72 72),Z1114,Z1114⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨Z2828,Z6378,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4298 u56 56) u120 120),(R (R Z7572 u24 24) u83 83),(R u1 Z195 1)⟩,⟨Z1321,Z5233,Z1321,Z1321⟩,⟨(R Z2184 u108 108),Z5723,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z6568 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u14 Z477 14),Z4525,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1505 29),Z5363,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,Z6842,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,Z5489,Z1752,Z1752⟩,⟨(R u113 Z2554 113),Z6084,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3732,(R Z7101 u83 83),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4047 u72 72),Z7356,(R u1 Z45 1)⟩,⟨Z1139,(R Z4867 u72 72),Z1139,Z1139⟩,⟨Z1969,Z5644,Z1969,Z1969⟩,⟨(R u122 Z2990 122),(R Z6430 u83 83),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z270,(R (R Z4356 u56 56) u120 120),(R (R Z7611 u64 64) u83 83),Z270⟩,⟨Z1374,Z5265,Z1374,Z1374⟩,⟨(R u44 Z2245 44),(R (R Z5748 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3313,(R Z6626 u64 64),Z3313,Z3313⟩⟩,⟨⟨(R Z536 u12 12),Z4553,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),Z5402,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5868,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,Z6911,Z3564,Z3564⟩⟩,⟨⟨Z925,(R Z4783 u72 72),Z925,Z925⟩,⟨(R Z1813 u103 103),Z5508,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),Z6148,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3773,(R Z7151 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4227,(R (R Z7500 u64 64) u83 83),(R u1 Z92 1)⟩,⟨Z1177,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1177,Z1177⟩,⟨(R u39 Z1999 39),Z5671,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u123 Z3044 123),(R Z6472 u24 24),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z314,Z4422,(R Z7662 u24 24),Z314⟩,⟨(R Z1437 u12 12),Z5298,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2299 45),(R (R Z5783 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z6725,Z3339,Z3339⟩⟩,⟨⟨Z564,Z4650,Z564,Z564⟩,⟨(R u93 Z1594 93),Z5429,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2481 80),(R Z5986 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3613,(R Z6984 u92 92),Z3613,Z3613⟩⟩,⟨⟨Z992,(R Z4804 u72 72),Z992,Z992⟩,⟨Z1831,(R (R Z5538 u56 56) u120 120),Z1831,Z1831⟩,⟨(R Z2676 u120 120),Z6212,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3866,(R Z7218 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z148,Z4251,(R Z7530 u64 64),Z148⟩,⟨(R (R Z1250 u72 72) u120 120),Z5209,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5700,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6514 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4476,(R (R Z7711 u64 64) u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z5324,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,(R (R Z6806 u24 24) u83 83),Z3427,Z3427⟩⟩,⟨⟨Z724,(R (R Z4693 u56 56) u120 120),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6034,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3647,(R Z7056 u24 24),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1039 u83 83) u92 92),(R Z4826 u72 72),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1860,Z5578,Z1860,Z1860⟩,⟨Z2768,Z6264,Z2768,Z2768⟩,⟨(R Z3983 u72 72),(R Z7256 u64 64),(R Z3983 u72 72),(R Z3983 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35784 ok35784)
