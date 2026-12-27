import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s13840 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 134702859493557) (lf 8389566517) (lf 100060390408208)) (node (lf 25840603766799) (lf 1548349) (lf 3490077) (lf 810740296735686696)) (node (lf 1302685) (lf 57729259986953) (lf 85766403489808) (lf 6051198663690790535176)) (node (lf 3020251173) (lf 7852564517) (lf 1144014371850010678) (lf 130853024677926))) (node (node (lf 4630814725) (lf 100617327796375) (lf 140204310421687) (lf 139646433067024)) (node (lf 14161207443) (lf 12685058205) (lf 3424567) (lf 963864884029227052)) (node (lf 95119098552453) (lf 13624729743) (lf 138546787147792) (lf 130851011411976)) (node (lf 7449468967) (lf 16577798375) (lf 864776894657298448) (lf 130855037943876))) (node (node (lf 11208302727) (lf 4362543159) (lf 1711436585662906428) (lf 7895990175650529263644)) (node (lf 118209782145171) (lf 12953575607) (lf 3490125) (lf 864790089333997620)) (node (lf 6715398561535624495238) (lf 12618104422856248672278) (lf 86866250981406) (lf 91268994875406)) (node (lf 4362461201) (lf 15906726091) (lf 1144001175226662928) (lf 4362461201))) (node (node (lf 1006739467) (lf 864792845495992488) (lf 140204243271870) (lf 783713201413275678)) (node (lf 1286173) (lf 614467) (lf 3539321) (lf 1135012667535720512)) (node (lf 128104447402121) (lf 8523603999) (lf 1135001675037114412) (lf 9076626829067826954262)) (node (lf 12282388627) (lf 140203773485231) (lf 1144008871808172048) (lf 12282388627)))) (node (node (node (lf 1335429) (lf 6936804533563976614036) (lf 16443662517) (lf 1144014369366392848)) (node (lf 10671480967) (lf 8389140541) (lf 3440927) (lf 1144006672785145896)) (node (lf 303139) (lf 1925323) (lf 94562496643088) (lf 90169080578056)) (node (lf 59926403915789) (lf 15638241477) (lf 5100863555) (lf 108863999754296))) (node (node (lf 10000375941) (lf 135802505322663) (lf 135805189939383) (lf 6346391615862070296604)) (node (lf 99516339626131) (lf 16980091037) (lf 3350935) (lf 1135001672419475500)) (node (lf 8412526037914533249156) (lf 14430134419) (lf 774708756574732316) (lf 130851011411976)) (node (lf 105015105872015) (lf 16040911047) (lf 1134992876326060048) (lf 130855172161606))) (node (node (lf 11208417415) (lf 466999) (lf 139104597409980) (lf 864776895194464284)) (node (lf 819742003734659206) (lf 12819292335) (lf 3490135) (lf 1144013269854912564)) (node (lf 2751782949) (lf 118211594469526) (lf 783718705078321192) (lf 107761669537806)) (node (lf 368681) (lf 8389500973) (lf 92363808899088) (lf 368681))) (node (node (lf 24740957921293) (lf 516157) (lf 3547567) (lf 864777994706092062)) (node (lf 1279072875734867980) (lf 1663171) (lf 3391869) (lf 9371909865326282195008)) (node (lf 128105521160329) (lf 1990885) (lf 864786796906020910) (lf 135249997512726)) (node (lf 1482805) (lf 16040911023) (lf 95662343831568) (lf 1482805)))) (node (node (node (lf 1204363) (lf 9002857884217955877012) (lf 16443547829) (lf 1135012667535654928)) (node (lf 9346855575561) (lf 4094009373) (lf 3162407) (lf 810742496027377708)) (node (lf 1351843) (lf 12249052438445024641036) (lf 100066497314832) (lf 101164197019656)) (node (lf 846771849111306380) (lf 15906676901) (lf 138549404860492) (lf 129754720993336))) (node (node (lf 13221666949) (lf 9076653869361651925142) (lf 1112522164304265398) (lf 756690504137375772)) (node (lf 12147990677) (lf 4362592287) (lf 3522881) (lf 7896071250339426730030)) (node (lf 88859811120682653817520134) (lf 16376283332) (lf 85766739353628) (lf 81373255860236)) (node (lf 1071961176664260750) (lf 1908841) (lf 783713199668314128) (lf 1933420))) (node (node (lf 4899086345) (lf 466997) (lf 2089087) (lf 85767007830044)) (node (lf 963870386419851398) (lf 17114325167) (lf 3342691) (lf 9371810780636921724982)) (node (lf 2751782921) (lf 1558297154291384394) (lf 1144006675268616232) (lf 135249460641806)) (node (lf 532521) (lf 139104127590573) (lf 783720896249823248) (lf 532521))) (node (node (lf 95118293049483) (lf 1414164371881738282) (lf 3375385) (lf 1134993975838048286)) (node (lf 1288063580368977934) (lf 1630279) (lf 3539325) (lf 1135024762163740744)) (node (lf 3154485291) (lf 1892515) (lf 819754099167117364) (lf 129753378816036)) (node (lf 93091568025198314593337380) (lf 909421) (lf 1144009971319816208) (lf 93091568025198314593337380)))) (node (node (node (lf 872488965) (lf 93694038668630720082395158) (lf 8523800631) (lf 138546787188752)) (node (lf 1543675923) (lf 12953559213) (lf 3424565) (lf 864785691287486508)) (node (lf 88255274414894044227608610) (lf 1663119) (lf 5100822544) (lf 108860778528776)) (node (lf 8707709974640019669132) (lf 7449927719) (lf 774704900767711248) (lf 108864805060676))) (node (node (lf 2617434119) (lf 1515577) (lf 206716105719864) (lf 7084324429206577840156)) (node (lf 5838725143) (lf 8523341879) (lf 3424585) (lf 1144009971320029230)) (node (lf 127005875314855) (lf 1761367) (lf 783713201077731358) (lf 1146892)) (node (lf 3154485265) (lf 15638249640) (lf 86866250678288) (lf 3154485265))) (node (node (lf 9195012228) (lf 106115288719541) (lf 14093884494345342271550) (lf 9371909845535072895004)) (node (lf 3825377289) (lf 12953559225) (lf 3408249) (lf 1144014369366540342)) (node (lf 7046897705) (lf 6241755165) (lf 819749701120606252) (lf 134150351650836)) (node (lf 3691421747) (lf 138554371768492) (lf 94562832187408) (lf 3691421747))) (node (node (lf 94567463469188) (lf 1564851) (lf 3375389) (lf 7084333443002902364200)) (node (lf 10671546511) (lf 14430036103) (lf 3441023) (lf 9372081014206750490710)) (node (lf 11745452171) (lf 8929278100447367282850) (lf 1144013272338382900) (lf 8560118003799113007142)) (node (lf 134702591025331) (lf 16577880243) (lf 963869282075574288) (lf 134702591025331))))) (node (node (node (node (lf 1106053) (lf 134702591025301) (lf 7852564533) (lf 100060658843664)) (node (lf 9961448974183116652550) (lf 4362575925) (lf 3522845) (lf 7084369471799921393704)) (node (lf 1581215) (lf 57729259970569) (lf 89620801110032) (lf 6124985639985762959368)) (node (lf 3020201997) (lf 6778560549) (lf 105557948653632) (lf 1359910))) (node (node (lf 9463472261) (lf 135801968418983) (lf 140204310323415) (lf 1135024762163740688)) (node (lf 945853788350218387) (lf 16980091061) (lf 3359035) (lf 1135001672419442732)) (node (lf 99517145063557) (lf 130855441318030) (lf 139648916504592) (lf 134149546344456)) (node (lf 7449468943) (lf 15638257863) (lf 85766739034128) (lf 134153572876356))) (node (node (lf 13355786375) (lf 4362543159) (lf 1711436585126035516) (lf 810733699665920028)) (node (lf 118208171532423) (lf 12953575599) (lf 3539277) (lf 98961147363380)) (node (lf 8486322021408760414342) (lf 118211661586583) (lf 1134996726899245086) (lf 91268994875406)) (node (lf 532527) (lf 16040943819) (lf 774711497837576208) (lf 532527))) (node (node (lf 9597722763) (lf 105565532897460) (lf 3227907) (lf 810734799177547806)) (node (lf 1279055281468375052) (lf 680003) (lf 3187075) (lf 1144019866924679232)) (node (lf 101716168319113) (lf 106994141370981130044981282) (lf 1144008874291871788) (lf 101165136543766)) (node (lf 16308953267) (lf 16040943791) (lf 810743593928343568) (lf 16308953267)))) (node (node (node (lf 1138823) (lf 9002857885867424759972) (lf 16980549861) (lf 105557948629008)) (node (lf 11745222791) (lf 4094074925) (lf 3490079) (lf 9298122875837170237480)) (node (lf 319523) (lf 1663115) (lf 95668450738192) (lf 6789149491433807593480)) (node (lf 95119232770189) (lf 15638241445) (lf 138546787188803) (lf 108863999754296))) (node (node (lf 11074117765) (lf 135801968320663) (lf 1144050111280365782) (lf 711654507863588892)) (node (lf 10537312403) (lf 1564735) (lf 3375425) (lf 810743595270570030)) (node (lf 30239724216359) (lf 16309182611) (lf 810737553593761820) (lf 78074720927756)) (node (lf 855780147877691534) (lf 16577781959) (lf 1144000075715018768) (lf 135253218738246))) (node (node (lf 13355901063) (lf 4362543157) (lf 16980541628) (lf 864776895462899740)) (node (lf 963857191810515078) (lf 12819292319) (lf 3391835) (lf 1135006070465986612)) (node (lf 31338833174565) (lf 135254360342678) (lf 810740302842593320) (lf 108861181181966)) (node (lf 4362444817) (lf 7315497005) (lf 92364077334544) (lf 4362444817))) (node (node (lf 42333143965709) (lf 499763) (lf 3383707) (lf 7896071241543333707806)) (node (lf 10537312397) (lf 1728707) (lf 3416479) (lf 117653516157000)) (node (lf 828755251310133384) (lf 1876131) (lf 95662344003630) (lf 9076626836764408348708)) (node (lf 31339638464533) (lf 17114718383) (lf 95662612267024) (lf 31339638464533)))) (node (node (node (lf 1335435) (lf 9002857885867424645268) (lf 1135041812513980596) (lf 1144019866924613648)) (node (lf 1140973581) (lf 8389107757) (lf 3211559) (lf 9297969755648862617644)) (node (lf 1368227) (lf 12249124504285601153036) (lf 105564055535632) (lf 8560117987306438590472)) (node (lf 1062952877763674276) (lf 16443547845) (lf 1135024764781297750) (lf 130854232637496))) (node (node (lf 13221798021) (lf 9076626847213796245654) (lf 1144050110474928310) (lf 7895963154052764991516)) (node (lf 810733704834072708) (lf 8523358271) (lf 3547567) (lf 95662612480046)) (node (lf 100617059377319) (lf 14094467220) (lf 756694358199435294) (lf 90169349013516)) (node (lf 1071961176664227982) (lf 860233) (lf 810734797835190288) (lf 1949806))) (node (node (lf 4899282953) (lf 4362543145) (lf 1720444884563640382) (lf 1134992876326420508)) (node (lf 1543675913) (lf 17114325151) (lf 3482023) (lf 100060658991158)) (node (lf 7046766631) (lf 1728715) (lf 783720904101576748) (lf 82473304375316)) (node (lf 335889) (lf 138554371817700) (lf 810742494416699408) (lf 335889))) (node (node (lf 95118293049477) (lf 1564861) (lf 3408153) (lf 1144001175227007006)) (node (lf 1288081174635470870) (lf 56630687899719) (lf 3359103) (lf 1144031961552699464)) (node (lf 11745468587) (lf 1990891) (lf 864790095440904244) (lf 1343524)) (node (lf 93091568025198314593337364) (lf 16577896691) (lf 864790088797028368) (lf 93091568025198314593337364)))) (node (node (node (lf 1409392645) (lf 93696104730989123407855654) (lf 7986667575) (lf 139646433034256)) (node (lf 10134659219) (lf 12953559197) (lf 3506485) (lf 864785691555921964)) (node (lf 88255274378863047984037892) (lf 1958087) (lf 117658683621392) (lf 108860778528776)) (node (lf 1062952877763625100) (lf 7986798631) (lf 783712100156669968) (lf 127556503011396))) (node (node (lf 4765048839) (lf 35737953558581) (lf 206715971502136) (lf 774704902646890524)) (node (lf 5838921751) (lf 4228243487) (lf 3457353) (lf 963865983540887598)) (node (lf 100617059360903) (lf 65426780905495) (lf 810737553727979550) (lf 129751768203276)) (node (lf 385069) (lf 15638233256) (lf 86866519113744) (lf 385069))) (node (node (lf 92368171745412) (lf 101717107974313) (lf 17114775790) (lf 756691603649003550)) (node (lf 153935386165268) (lf 106115624304824) (lf 3424633) (lf 9298122883533751631926)) (node (lf 7046766601) (lf 8389369885) (lf 819749694678155308) (lf 9076536757075279380502)) (node (lf 12282405043) (lf 1957999) (lf 94563100622864) (lf 12282405043))) (node (node (lf 94568470126730) (lf 1564843) (lf 3391773) (lf 783718698971414568)) (node (lf 12819095703) (lf 1035945575395639430) (lf 3506559) (lf 76974940848136)) (node (lf 15772016811) (lf 1876069) (lf 864791194952532022) (lf 9076626837863919976486)) (node (lf 134702322573477) (lf 1108019665060905138) (lf 1135006070465789968) (lf 134702322573477))))) (node (node (node (node (lf 1138821) (lf 134702859460757) (lf 16980549875) (lf 963870381587218448)) (node (lf 10671480971) (lf 4362575917) (lf 3359007) (lf 7896071247040891846696)) (node (lf 1581213) (lf 1477237857281687620) (lf 86865915133968) (lf 81372987424776)) (node (lf 7315234853) (lf 15906709733) (lf 1135012670153392192) (lf 8781713119864653971494))) (node (node (lf 10000343173) (lf 135801968418967) (lf 140204310323383) (lf 1144031961552699408)) (node (lf 1220629) (lf 12684992669) (lf 3391803) (lf 1144008871808401452)) (node (lf 125906229469349) (lf 1761491) (lf 139646432993296) (lf 1114120)) (node (lf 25841409253391) (lf 15638257831) (lf 85767007469584) (lf 127556637229126))) (node (node (lf 10134610055) (lf 3825655849) (lf 14020088509751603462204) (lf 819740898920677404)) (node (lf 118209782210711) (lf 12953575583) (lf 3359063) (lf 963869282075738164)) (node (lf 8486322024707295297670) (lf 135804116066455) (lf 1144003926154002462) (lf 101164599672846)) (node (lf 385041) (lf 1941613) (lf 783718697226534928) (lf 385041))) (node (node (lf 909820592747806859) (lf 105565532897448) (lf 3449251) (lf 7084369466302363254814)) (node (lf 1279072873654419468) (lf 1614019) (lf 3219847) (lf 963875879145537600)) (node (lf 128105521160357) (lf 1892581) (lf 810743601377476654) (lf 127553416003606)) (node (lf 16308920467) (lf 17114718439) (lf 819750793317302288) (lf 16308920467)))) (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 139104664461493) (lf 105558217064464)) (node (lf 11745353871) (lf 4094074909) (lf 3178789) (lf 7084333445201925619756)) (node (lf 352291) (lf 59928551661581) (lf 98966985670672) (lf 91268592222216)) (node (lf 130303739125925) (lf 16443613413) (lf 139646433034307) (lf 135252279214136))) (node (node (lf 13221601413) (lf 7010591510958326464662) (lf 1144050111280365750) (lf 711654508132024348)) (node (lf 99516339626117) (lf 4362592311) (lf 3408193) (lf 819750794525327406)) (node (lf 88858040197222780681601030) (lf 14161584277) (lf 819744752848519196) (lf 6051198665889813790732)) (node (lf 1071961176664260774) (lf 16577781927) (lf 756691601501437968) (lf 1900648))) (node (node (lf 13356032135) (lf 4362543157) (lf 16980476092) (lf 7896071240443822080028)) (node (lf 963870386419851410) (lf 17114325175) (lf 3473755) (lf 864791188845625398)) (node (lf 22542605918217) (lf 778333) (lf 819747502097350696) (lf 130851414065166)) (node (lf 532525) (lf 68726792233005) (lf 963862685005709328) (lf 532525))) (node (node (lf 42334217707533) (lf 516147) (lf 3178761) (lf 86866519457822)) (node (lf 103364630315148) (lf 42336097181701) (lf 3441021) (lf 138546787221576)) (node (lf 1044936279962468516) (lf 1925351) (lf 1135002774548742190) (lf 101166076067876)) (node (lf 64325255864357) (lf 1144045712696983726) (lf 963865983540641808) (lf 64325255864357)))) (node (node (node (lf 1335443) (lf 1499191) (lf 2023543) (lf 5100863504)) (node (lf 1140973577) (lf 8389107741) (lf 3326247) (lf 819749695013699628)) (node (lf 1400995) (lf 1663175) (lf 105557613084688) (lf 101164197019656)) (node (lf 1062944631225090188) (lf 16443547813) (lf 1144052854756982908) (lf 134152767569976))) (node (node (lf 1543626759) (lf 9076653869361651826838) (lf 9372058511608756486326) (lf 6420241642551826022428)) (node (lf 1237015) (lf 4228309039) (lf 3162439) (lf 963865983540854830)) (node (lf 96218610196615) (lf 16376283284) (lf 774708756708950046) (lf 101164465455116)) (node (lf 8781505959233624260750) (lf 860201) (lf 819741997224149008) (lf 1998964))) (node (node (lf 79791760605864921497911300) (lf 532537) (lf 1720444884563509310) (lf 1144000075715379228)) (node (lf 3825393685) (lf 1581121) (lf 3252619) (lf 963870381587365942)) (node (lf 7046766629) (lf 1720522) (lf 810742501865848876) (lf 101165002326036)) (node (lf 532497) (lf 130307833233580) (lf 819749693805658128) (lf 532497))) (node (node (lf 774704907278172292) (lf 1548467) (lf 3424537) (lf 963857187447865374)) (node (lf 1288081174635470862) (lf 12027736550504384708614) (lf 3383707) (lf 1144052852273938504)) (node (lf 11611234443) (lf 1925283) (lf 963869287243235380) (lf 130852890460196)) (node (lf 101716973740197) (lf 16443662515) (lf 98960878764048) (lf 101716973740197)))) (node (node (node (lf 2483134469) (lf 93696104730989123407855638) (lf 69826975031351) (lf 117653516156944)) (node (lf 12013707411) (lf 16980123837) (lf 3359031) (lf 7896071249239915102252)) (node (lf 88255274414891845003001860) (lf 1630351) (lf 117653516083216) (lf 127552476479496)) (node (lf 3154468879) (lf 6912794663) (lf 810733698323546128) (lf 1605700))) (node (node (lf 9597689991) (lf 3825655861) (lf 2072701) (lf 9371720694350722990108)) (node (lf 47832447049751) (lf 8523341871) (lf 3440973) (lf 9298122879135705120814)) (node (lf 127005875364007) (lf 12618104422856248672326) (lf 819744752982736926) (lf 130851279847436)) (node (lf 4362461225) (lf 7449976939) (lf 963857187447488528) (lf 4362461225))) (node (node (lf 11275411590) (lf 106115288719529) (lf 17114775742) (lf 774706002158518302)) (node (lf 153935386165256) (lf 565315) (lf 3449251) (lf 105558217130048)) (node (lf 101716168335497) (lf 8523604055) (lf 864785697394393132) (lf 9076545764274534137878)) (node (lf 12148170899) (lf 8523735087) (lf 963864884028997648) (lf 12148170899))) (node (node (lf 94568470126724) (lf 1466539) (lf 3440925) (lf 6715425583125804515368)) (node (lf 12819095695) (lf 57729259987013) (lf 3539327) (lf 78074452492296)) (node (lf 8633859947400709554314) (lf 7047258149) (lf 963870386754863158) (lf 101166210285606)) (node (lf 134702322573461) (lf 2007157) (lf 1144013269854748688) (lf 134702322573461))))) (node (node (node (node (lf 1204357) (lf 134702322458773) (lf 139104664576181) (lf 1135007169977434128)) (node (lf 11745222795) (lf 4362575901) (lf 3408159) (lf 963862685005971496)) (node (lf 12886196380) (lf 1477220814650114056) (lf 94568939094032) (lf 82472499068936)) (node (lf 7315234829) (lf 16443580645) (lf 1144019869408149568) (lf 107764488110136))) (node (node (lf 13221568645) (lf 105015642742935) (lf 140204310192311) (lf 1144052852273938448)) (node (lf 3557007381) (lf 16980091053) (lf 3522875) (lf 963864884029259820)) (node (lf 125906229502117) (lf 16309215443) (lf 756694358065217564) (lf 129751499767816)) (node (lf 61026049777679) (lf 16577847527) (lf 963856087935844368) (lf 1622086))) (node (node (lf 11208351879) (lf 3825655849) (lf 16980541676) (lf 7896026204447548293148)) (node (lf 118209782145159) (lf 17114341567) (lf 3408215) (lf 1135006070465953844)) (node (lf 1384489) (lf 135254360342726) (lf 774711505823563816) (lf 101164599672846)) (node (lf 3020234769) (lf 8389501005) (lf 864783491727163408) (lf 3020234769))) (node (node (lf 1155085) (lf 105565532881064) (lf 3514795) (lf 819741998432305182)) (node (lf 1279072875734867988) (lf 1630403) (lf 3375485) (lf 9298122889031309770816)) (node (lf 128104447385737) (lf 1925349) (lf 819750800632234030) (lf 1228822)) (node (lf 8929043885775664726162) (lf 140203773452463) (lf 864786790262095888) (lf 8929043885775664726162)))) (node (node (node (lf 1335431) (lf 9002839869819446395028) (lf 16980549813) (lf 963875879145439248)) (node (lf 783713206178758790) (lf 8389107765) (lf 3195173) (lf 810742495758942252)) (node (lf 417827) (lf 12249124504285601153092) (lf 98960543219728) (lf 8560036922513145774088)) (node (lf 130304812884133) (lf 15906676933) (lf 117658683621452) (lf 1507384))) (node (node (lf 11074183301) (lf 9076653869361651925158) (lf 1144050111280234678) (lf 7895918118056491204636)) (node (lf 10537312389) (lf 4362592303) (lf 3440961) (lf 864786790799114286)) (node (lf 88859811084653856798556166) (lf 16443285653) (lf 864780749122306076) (lf 6789068428839538032652)) (node (lf 1071952929991475342) (lf 15503777959) (lf 774706000279355408) (lf 135255768875116))) (node (node (lf 2751602697) (lf 3825639465) (lf 139104597409980) (lf 9371810766343270563868)) (node (lf 963870385950048390) (lf 12819226783) (lf 3514795) (lf 7896071254737473241142)) (node (lf 3825541159) (lf 761939) (lf 1134999476013858856) (lf 1163278)) (node (lf 368657) (lf 139104127639725) (lf 1134999473395925008) (lf 368657))) (node (node (lf 42334217805837) (lf 417835) (lf 3244303) (lf 963857187447832606)) (node (lf 1302559) (lf 125357547602052) (lf 3506557) (lf 139646433067080)) (node (lf 8560118005452542083208) (lf 1990887) (lf 1144009973803499566) (lf 107763145932836)) (node (lf 64324987297813) (lf 7449976937) (lf 1135002771930857488) (lf 64324987297813)))) (node (node (node (lf 7158066364012550996100) (lf 65424767508519) (lf 8523800663) (lf 117653516124176)) (node (lf 1140957193) (lf 12953559221) (lf 3391797) (lf 7896026213243641315372)) (node (lf 1466531) (lf 1958091) (lf 4832387088) (lf 107761266884616)) (node (lf 1062952877763674252) (lf 15369543845) (lf 711654505045000208) (lf 108864805060676))) (node (node (lf 2617368583) (lf 9076653868811560468630) (lf 206716105818168) (lf 6715389547731715719196)) (node (lf 3691241495) (lf 4228309023) (lf 3375433) (lf 1135002771931070510)) (node (lf 127005338443943) (lf 134154513055892) (lf 783715955963707422) (lf 129751768203276)) (node (lf 3154485289) (lf 15638249700) (lf 864777994168942608) (lf 2015350))) (node (node (lf 92368171745412) (lf 466985) (lf 1720444884026638398) (lf 1134992876326453276)) (node (lf 3825393673) (lf 1441187619047702584) (lf 3375481) (lf 1135007169977581622)) (node (lf 3825541129) (lf 8389369933) (lf 810742495423397932) (lf 1212436)) (node (lf 1466419) (lf 138554371817644) (lf 864785690750451728) (lf 1466419))) (node (node (lf 85771370446980) (lf 1548459) (lf 3490073) (lf 9298122870339612098590)) (node (lf 10551960982613777367054) (lf 15503909063) (lf 3408255) (lf 1144031961552699468)) (node (lf 15772000427) (lf 1990819) (lf 1135006073083625524) (lf 134151425392676)) (node (lf 101716973740181) (lf 16577880275) (lf 98961147199504) (lf 101716973740181)))) (node (node (node (lf 2483200005) (lf 135802505339063) (lf 140204310421719) (lf 138546787221520)) (node (lf 12013723795) (lf 12685058221) (lf 3408183) (lf 94563100852268)) (node (lf 99517413531813) (lf 1958031) (lf 138549404860432) (lf 129751499767816)) (node (lf 3154436111) (lf 16040927463) (lf 819740897712504848) (lf 129755526299716))) (node (node (lf 10134560903) (lf 3825655861) (lf 1711436585663037532) (lf 783712101901647900)) (node (lf 118208171532435) (lf 8523341855) (lf 3457357) (lf 7084369478396991160372)) (node (lf 127005338427527) (lf 12617996332616565440534) (lf 864780749256523806) (lf 90169483231246)) (node (lf 385065) (lf 16040960235) (lf 1134993975837704208) (lf 385065))) (node (node (lf 11275411588) (lf 106115288703145) (lf 17114710206) (lf 774706002426953758)) (node (lf 153935386148872) (lf 581699) (lf 3473785) (lf 963875879145504832)) (node (lf 128105521160359) (lf 6376054815) (lf 963864889196724268) (lf 101165136543766)) (node (lf 16308936883) (lf 17114718443) (lf 1135001672419213328) (lf 16308936883))) (node (node (lf 1171471) (lf 104466222563498) (lf 3473693) (lf 7084360464600666636328)) (node (lf 104464276177038) (lf 40136939708425) (lf 89620666875920) (lf 78074452492296)) (node (lf 1417261) (lf 7315693605) (lf 1135007172595253302) (lf 107763280150566)) (node (lf 103916265447573) (lf 7852679221) (lf 864791188308672528) (lf 103916265447573))))))
set_option maxRecDepth 524288 in
private def p13840 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22163de82d689730d8425c87bb10110bd61ce82f491070e3c01382ee8c2b18542d1806f0bb1211e1b08846910322040e181bb0bad22062e881cd0bcd055603785d0803b055400e487f80620f5a43ec5d90c7601ac34f487b804e0094199487985620b5a03ec2a300f921de03780e890eb0e3c1c6833087870f0c1aa4873817e030c00b440d880e10341bc4871852201a407441b38552112a0d7c1b304f606ba437c133106b20d40d6486d88321b32051c329014521ae14e844c808f011c0a0486987ba219e15f836108ad21961858064841b0294106486386ae110a253c41903b2129c22a409d87f2027241fc41709c7138c3e14459886e20fc22a40f788b21eec07b41b180fe06c2430c3dd08a50a4e154844c83e30d5c149418184de06040f8485f84da07ca428c35d10a12176159845490ab0a9c166844d08ba117c1e7885490b7047c104485987ba115a25cc36109490c3e25c830e90af12842444855874e017a270c46909c1214e274844090a3105c22a484f83220e44094484d823e082a425c325069108361fe820c8dab106436a4849814a083a423c2bf08aa1eec07a4845814e039a421c27b0325210621b883f88ca13e220ec41d08a920f605d821c894b0ae420c8454834f069c187447f8622129423f44c9899213ea25cc4b909dd1fae2768465087505de0c8817707a511b619a8331006213021b9c38d08260dcc1e94231816a1054118437d826606aa04ec09d03cd00761be801c86a300b417743138626069e252835080ab0e643f54019873200640488054825f076c1184055834e0154236812e86330c643fe401d803a060c407483b872a04a241cc29f032d20de01e8820902b0e7c1db4397872e04a2403c48f02391ffe16082da8fab076c1044667865e082a27ac17b06f113ae1b683d289bb0b3413f44d5807e015a269c4d30cde02dc36a44d3817602e433344d1859603fa041c19f025d00060008082899f009c266c04300b111be0b0805b8082016a000c46f0001132e16487d485f70ea417d44c1871e0bba25fc3a305f512ee1d68814896701143ff42e585ca1352096c807100904660848118823b042408e410b821604b2097c10b025d0bd616f82f4890712cc24144b9899e130223bc4cf08ed129626984be893b134c25d449989ba12e2231c4dd09310b9e27582e684e313ac138437f89ea12721b1c4d106c50d46266835085cf132c1a84271894a09c2000c463000104c601d8130846b0b9c11a411b86fe046a0bec11502f904a608881288283044c0a042fb85ce0bea0f3c11703cd1f0e14a87c285df0b9417741438092050a405c2cd10150ebe02683ae89cb0b94272483584fa09ec11741fd864a0d1a0cdc1fd04fd06560ca827703351f161df83d289530b243e2449589521252115c03d00b1050e089822b028520ce08581a7025d0516024811304560512418c087002d1fae08587ea905f0c841aa482d87820d52401c3eb100520ae16a8106905303e406544a389ea128c138482787e610aa068c11301a120960b4805c9047009402b40238046015a410c02300b1207e1a9834683ef07fc0fb827e842f042c10b43f581d6041a1cdc0eb005201da114c3f504fd088e111822904fd085e1cd8216903b11ec243413182160e74098481b842a0ce42184819885e10c41d388048fd7068409747e9864a0d2a26ac3f307260de211ac3ab00860bea119c23304f208d2237c4d508dd0f6600380030191084e00180ca841f084c13a820e81a301343f440cd85a21faa006c0d1001a03321ebc09b01650d9e1ec836707ad0cb6196835488670b24116411b821200740c4811a885f10bc1b78432828b0eb40a247ef85861fba253c4fd04e212cc25344a189ba128240bc32b01560cd240ac42d085608ac1a4406380c601da0bac11502ea005a10bc2170261204e0ed827e88db124423648118492095436644e389da136e21b846588ca136a25ac4e30969203e084811a901b00fc02c407d881e112a03dc2d308bd001603d800500f9202e213845c90130adc05b80f2879b102c202837885270a4c1e68442900f0b1c22e83a7053a11341df805e900b0b1c22f405f889611341f9838d06f1017602f800300b911d626e847490070b4423041e383c609fa400c1db045d1ffe07c808f0022032a3fec32506a91fee0b9819086870c541a1835489cb0e5c01982ee891f139424747f9813a09fa0d8c3db0361050e1d681428fef027c06447f5813603223f9c0af0156005a3f8c08d0fdf05cc0d847ed84720b6a3f5c3eb08bd0ebe08983af02891fa61d781428993133c26447e78532065a3f2c49909ba11f23f1c1d5038617a23f0c401051e11023efc17303591f761d083b687770d9421643b987720d941dd47db88ce13ba3ecc067078a065a3e3c2910f8d1f5e27984e68f9f0a343e747d5846e1f4e13e81b48fa3045408b827e832f05cc0cb47cf86b6100422047cd88d60b5a3e5c4ad08f713ac23d47c9823e125e14f819085d713ac24b42e985d20bac1aa47c786b60f2422147c583b605cc14f827e898b0d6c073446b89d212b21a0c46b098a0d023e1c35b088112c6246849189c61242234c46909611f0619283348f7f048c0b744e989d613a23dec4ab090b13d424247bb89f6122e267848a89e713d427947b9853e064a240c4f309ea12aa233c4670901) (q (ReplayFast.packedGroup 6 0x47616787f0803f007c08e44a78572129a074c28701d11c5e3c0874103421d32074c89301d1199e33382088df70ac444a4097810220c2049c0930dfa025c395415984aa171a0a1c143068d054e0a9871702b21c720bec1af02f9024e04980950df51c6613c827304151c4e40f83228e170444385470f854222c20a9c1530f360bfc3d2470b822a064a0acc2fd0e31054e18083030f2d0546151840d089d053e0a8814f02a60564385414f82a21c3c0a78712828b05141a349458b5e165c43b85ba928701ac314494183b60b34116420789ca081a49fc4110415081e1998207066118b603680690c5913760ed84dc927b01ac31c4931914617fa0eec7d103ba09fa3c0c1a3033e1e023a2c35306451cd614282890bbd1c4612485fe81231d1438880910e69069615d81a492530aec44a48dd879a112a466c29508f613a444788cd00ce24a224fc8dd03b224c424f47d7817223d444a437f857a1f5c431421986b221120d2c48506fe128c07881a50431237e192889e88871f5c22143ff85360ffa1cac3950825048609088de91ef0b4c15487d111ed24e6112893892770c6c4024939813e0fe40f3421d856e087244ec2a500e622723fbc0490fed24de2428894926b031444b407980f22082499c8d90912128420c88dc926305c4145827091bb076411e88dc88ef11dc0f940df857e037a497c23d03e510ce03980ec82b70b2409982bf06c210cc0ad822e92430934490492d854e09fa495c2d30fa211341e7886092530f140ca47e58fca211211dc23b120d1f6616182990fb11eee09982c90f75249e09982c90fbd23e615988f88023004400380768363121427981b0924b0a5448249238506246a490c7cd0f9d247e1478862923b092c449884482db0444089816c92370acc48cc24d05ad245e25584f310a1245624284f31112219c03f83db036923ce1f9842c88070b041ffc25d05b50d8e1ff840306c520d6164813304ba23cc24584fb1136219c20a83db106923ce12e82bf06c22224079807f016a0df413e8432893723cc23e447788ee126a489c48309e21f82488c22103551f660b987d909ee121c0d8490f87ba1e4a486c38b0329242e1ad88ff0f9d24261ad8844920f0ab416b47d9852a0d6c23d84e90fb106c615f81b0920b055c3ed886291470adc451490386ca104a3ecc88f0fb2110a42bc47b01cd0e5e0198396843b02f41af821d10ae03ca480c2c305b523fe277846710890f9e009800900ed0f861f083e680f3002c001807891fb0d8415f80f291f70a8c207844e91130afc444484987fa2122218c3ad086123e6455845687d30c243fe43e387c60fa41bc4029805200ac10748f7852621841df807a904722dc02c40239046008c076483d883620f247ac48911e711d406d423186c20afc24284f3046123b6165822e914b076c45240df90a213ec245889480af095c02780de807b00f402b446b88d61f0a468c25701b922be1d6842c88c30e7c23048938f960b5a09fc86507d2005c09f81b490c3224c03d83a700bd210e42182da856b0ad443041f5853e07d4476477988be11741ef88ae8283002c0a0415b882a02d446840e580d603920abc295070505460ab815b02a21de2262c2950989233e15f8361119e219a478c0eb03211eee15f87ba91df076c11648b7807e22da407c29506b6203a056c0ad111d23b60c6827e88c30e8423048eb84fa064245ec2bb117923a63c7876701ae1c92473c03f019d1eee0b981ab0fbe01fc1ed87bb1111239604687ee91c7009410748bd87ba22f43ddc7bb10cd238620c845291bf01cc0c848dd816e087246dc415016a08da46cc3611011235e0018140914f0ab445348bf814a22fa430c41910c10e461c8821082df0e840b7405f85d2017a46ac0670331234e1438382915722ac27e48d19136233e3dd80f28463226c11880f28363219c0d8888891830fac46048c784f2082245ec3611179022604488c6919b0d6c22141d783ae128a418c2bb01e9022e045883091970d6c14a80ad01cd22a604082bb115102b63ed87c2815302a4056801691930ac412a88851129231e0428016918b09f413b84f4918709f413b820a87f7077c1fd48c185a21fc20eec1dd002d22fe1fe8210915f109445744f58fa213d413f48bd810203d245dc36906ca10c21c0c381042122d614f88b49173221440448b7807a07ba45ac19303ea09fa459c2d308c122c605880ec87cf0f9c1bc48af88420de2456c2ad0f9922ae23482d691530d7c07a48a784860b5a452c2cb04fd228e05e88a186be03ca448c29f023e22441084863878e218a438c35b10e121663e3835b0fb621c21c0c27d033106061458180803300dc00c42bd857a216208ec381023921161468844909b0a7c4264829808a20a2041c037010521de148887691370d8444d441d85721072447c295111d227e15f848509e60d8444d80f3082a02d41a5487786b221da44ec0af01d9226e15f8454841b0a541ad847b09d2039c10687c2886704cc219441d86ba107244cc2cd08b90e0e1ac8382912f0b3c04680fe89a30314268489586be02e4079437d85920df2449c2d308b9224613e8275023e064a447c35b01d12236324806b0db9203e074848309e2110a1c1c06b01d107be16980fe823b07bc08e402180420e0c407488b884e08da444c36101e9221e1ad82950885) (ReplayFast.packedGroup 6 0x8ca155c2ab056611144738592888b0aac1598287022e04441ad8445058a1f2c1fe8401014a15d4108829f0abe072c28d44458566239a155c37706e210ac2ca825506b6045408884a70ac60aac23d84e9111e221c3f08067078a11142bc42ab850e044c08b8473095a0b5c155822f046e02d448580dd0a4615e4027825b0aa1129e0e58522893f11ac14381170222129c2ca8581093e0ab44a782c5095a0ff4200847b0af213140528211053e158c4388522894f0a1c08b81110566129c45884ab095a13cc23d84e910a2164c16284c5111e1f3c1fe80a50aea084414f858f00de157a253c111048615fc2be8417119a05c224fc2430b0111ae0ea84fe888b0a7c0cc43c9851222b4220412b825609042a542c588d60b5a14dc7250ece034c3ab428b8596044c08b80c51115091e15882ad0a7906de26281a1814a1f02071c06901c5060616987d082e301d40a4416d85ae138421c4149829205ae0ea81cd0a0d052628981cf0ab903de4b480f682571574120855881ef15c4125857a80eb01d416182c703020ddc03a82c705820dc4216828b02e20b0c16282ab0226003c00a812b04be032429983610292152420c80b70eba067c0d080f68293044c0888419016e1d6c0a4875c8257044403a827302e2045c104820b06ee0b1c1608371085a0a2c161811302d606dc0b6812b0a8d06de08981110a921064123877b02921daa0b6c1b7081e02941fe816d0a9d05ae0b8836b02d60dc41db428b82e201d41608273022e04442ac828b0a9a097c1058209081e02941fe857f016214b2145c2c1058606dc2b3417180ea0b140b882c30a6e14d40dc850282e305c403a82c70586060614d856282e305c403a82c3030201d416082ab051615640dc851085170a2c0dc89330aa90a2e28685070832127a0c0c55305820b0c2b38565016e060424388fc83030b041618567047a076414582ab05d60604138417187fa224c0b8429b837615ba0b8c07505860b0416382c512c605c414d83c5058e0b0416282d9088a10042bc8361094a13dc2748887020a14aa14dc377058e0b041b8842d0586129c1e4829a894f06ec2b64445880215c216cc4010a750a6e3d784010af210642b841718b2a15dc2a1857f0ada0a2c1b08171094d07ae20c857e82db02c4465852682d7097c0b6407580ea045408b829d04fd01d603a8115022e0b6413f40758fa201d414b856106d60ddc2098963052e155414d85290222232c3ca8777014a07aa03ac7d1053605ac03a84448a970f242bf44458222061e0c3873280eb0024009807482d71f440b5829b052e13fc28f850d06b623fc443416b8fa20a6c14b828100120054088801300ea25dc059870102d6257c293854b0a9e151c447835b014e120c27882d9088905ae4bb811302220b640b54701802a002405981130222071c4b0804f0e02052438149778012003c02c4975822a045c14c827e91db044c0078015022e032c47680ce8e270d0c389497381c2041a4b8c3fd03e5151615882b30a8925be28f88b112db12b423d88d30b2107be0f7831f00f523361ae885d119a13da296c8cb0a5925ae146891c92d308f4120857292cf0aa43e8496586e2044c1bb8117045a08cc166842a92c71554200856092c31554053852892bf151c03485268847108c22d480182662002418c8310bb60f1c2ef407785860a5c16d40038016000c03b495d89361312442c88501e5256e211841f06f12486159825511cf214424088b090cb239c003880c810f05cc038808710c92376163845c8f970a1c3e588b08fe302943f8487f866a21fc19848c5856621ce1418920877f117402f845e831f0f941ef8378831b06340c7827e8753103c3e0405f874e11341df805e85d30efc1d4837882a30ba40a841dd85d2077242ac2e911b902a617480a887c70ba41f143e185d20f8209fc2e9027d1de6174877881170ba4045408985d2022227ac2e909e91fce17488c48e5f0ba4439440d85d21032365c2e90fe51a4e174885482eb0ba40ba43cd85d20f32096c2e902590de61748378802f0ba400b4691852e1cba1e5c3cb07920f1c34843cb8d960f2c34945338a6614dc0db853492b3092c3de4957864a0cc24aac0ed06660cd4016839305dd254e13e82770411254612882550cfd084e0038212929f0a1c45348b1850e22c2097c2c1025d1f7e16187de91eb0294073412f84b204ba44ac2bf11291ffe14b87fe8887110c43347bd8df61ef443c48c7814e036a397c8c705b51cb637d80b911e91116397872d03da061422249178566245a3ffc2590ffd246e14488c8922f0a0c48b891a929b076411f841b043904ae20c824702561dea3e5c7cb01cd252e14488a6929312a41334021830a00824a3c18509611cde0c187368fb71f6c262485b83b60a7c42d491986b60c3c443447f80d611fa488c0a5098922c615982d68fb71f6c44348ab87fa029446543d580ce203a1b6c36506da0f523e6c2950f9a221a258c39d0292020c258802091270a74225416382c60172399c1850e65210e1c987c090630f2c1e4861e905b09f4488481d816e202411e88f48eb31c9406c875683d707ac0f687588fe311ec26247a59156217238cc2970e320b6a3cdc2991085112614e844887030a7c08f83808f2f21d441683d28e9b131440e80f28e830afc428472b85062462072c35901c9))) (q (ReplayFast.packedGroup 6 0xf9c1bc8520861f11841db41a189d211ec26281a10f85085e10b8519042e0b7c2c4430785de255a182c35912d50b7e16e82df00a21c943ce84cf0f4d08ee16e82df00a20c1a10bc23b060a075416e82df0a2e085c19283b308250c1618783cd07da0f840d983fd05ba0b7c1d98305093a137c12a843a87db0c3c1f0858d0b160aa41ff81c30ad50c3e16e82e1061d0f8611d83a981de20aa11dc23b07da0754282423b84760de422283e106b2149412a844112421f2c28e80a507511106292850f056625aa11dc23b05a60b440e1853884770de41f0835905ba0b8422282d908820a9c151823b09860c44037850884770a1c234848310ee156c11d855686f30b74170837888830f841138440888b0f842904441839a1422209c305113e12da206c31b0f410ffe16882d8861f0a241ab830e87db04040ea8500861f0f1c187886287cf1454096852487c70aa416c43e185ba0b84469835908fd0f4e12a88b0842f085c28e431385c60b841ac806b06250f360ea852085cf02c43e0421785be085c173433f851221e2173c2e305c20d7c17384c7067d0efe1e3888686f30f1c48c4217842e13243a04377859a0b6219fc2e305be02e419f4375852e204a19ec25712a105ae24284f302d5085e1a7834d082e0cf20a5c14b042d0dc6164825d10dd0dae04581b485d309e43e9410b833e00dc085400f871a0f0410040098012003a172c00905d1063e004818e80bf002402f42d980120efa0a8c00902a10abe00488548153002405442ab80120f8a145c00907c1004e00480128117002404540898012022213dc0090e5d091e004840c84530024365422780121a4a10fc00905c9080e00483cc825b0024096420180120de200bc009002d07fe114844a82870a7c26e406181a2050a01ac227044209fa000c03500c20002051c1e1014507de154844e8303060443041eb850625620b8c279105904fe01284d4822f0a64480411584f61fca089c23f108104461b8813e81ef0adc499408f849220f203ac2c107fd0056153892a80270b343bc400f92b61172004c17106ea0dc40898115022e00240098299002a01d407b892d07da142c007871680eb0a64385837506d60f4a00ac115022e0b1c13f4013801205c408a811100261c2c0ca87b9054e0a940338015011e161403a852e811f0054033808f03820abc235851f06b60934074408f88d615b403ac35b1226223a009c00900ea070c009850a80eb0dd41b583d301ee144a004c00902e2045408881eb01c201d4047858503ee120c2788887078a1ee4485857283ef0d6c08a8111111e211403384970ae507ae0f58171011e00240b8837506d607dc297400982e207fc070807503fe038400441ff86ea0dac0f5846b03ef0a941e9870a83d703dc27f896705920b4416785110a4612e428141b785a209fa0b5c8890346219a047c2c312e9004e0ea81c50ad1003e007801301fa023a0a4c28d070503de0ea80f68257080c13140f780ea041403a8967020214fc0e2856905a20b242c384b90af501d61f38115022201d40a482a7032101d608a8111053a064403a40e7850e0d6407340b387ba233a00ac573001303dc23580b3036e00241558113022e044412a84450a360054139822f084e138200ac111002a07342ac4015850e0ab448385270589002607b836b001200541bb816b036e02cc095846a836f03dc235824704aa07fa059c0f706d6002400a837702d620ac23580f7047202cc20a811503d606dc169818103ee08020f5c239088210540f581dd818a1fa20dbc11502221654291835b0396158c14f87e905161f340ee80e8816703dc1b58009002a0ddc0b5846b01ee087c0db80b305aa0c941a5828b082614b2145c2ad056615140628580836f08e414382d7058a12b41fe847b036d087e07b846b043e091e15882b3055a150c2ca828b0afd06861fe81a0843f08e40ffc28705ae25b428f41dd878a2352059c23901ee11ac1438009002a077410f80a5016607fc16c8427030215fc1238543016e253c44284ad069a215a16cc32504720dc41bb82d90859087e11c87c107fa087c4b78594843f109c2bf894f09b612ba0eec0f708d60dac004801506ee05ac11c8287022e04440ee84270826060412382d7058a12b41fe847b122208420eec23906e20ddc216821f03ba110624f841383fe080610087c083bb002408a800f0026129c2b1829f03b90b6608a8595116212ac44f88a50a850aae07b836b001200541bb816b882602cc3e0412b853e146a07bc2ab08d614ac07b8181121605ac14f81d50a1903de00a800f01960b5409582d90472259407b42d986b60a1c28384f108820b6415887bd123a15d2283c28708d2120c43c84c5014e14ea095c115022204ac447806704aa125c283412b802a003c06582d50226120c27888870a6608e44a0851b053e04aa299c48309e2221c1e2811502221ee4283c507056214ca283c28705ae12b427485070f7a14ce0e685348a5711ac29585770b22002400a80b3014e147c1f3806b0e6114ae16a82ab0a560a7c296c181020d14ae0e685608a53096c400452787fa12b43f8820e8a37045c0888209841622ac10445078f8e157a270c4a70ac51116159828706b6111224fc2b3050e045c088835b058a22fc3e54445858a21243e542ab88d6127c1bb83710856044c155823911da) (q (ReplayFast.packedGroup 6 0x127612885f282f305e422e4499823e1fea24bc5d710ee1682240c2e30b6511fe0f885a880571fbc3ef802b027a0802104c2b1041111ae43a831288c30a1414185d288bf097c480445d8592204a1f4c59700de16ba17cc7eb0fc1080e036894281331ff418583e905ee0be4101809883270944463415582aa01ac036863482ab05542cd41758062064a032c17500c90b8615b82e088af0d4c4aa4311862220121e9c28d07a50dd61608374844308843fb437d82e60df2225c2c90a510b1614382c4888b0ac444241118116044204cc2290f81000604c8000888301bc2eb43af83aa07140e7868c828b0ebc0a2834887ff10642f2414187460d1a023c04709a205041ff4145875e051221bc38d04210c461638310805705cc14c802a88630c941994413870a24321ddc36907750ffe26888d705b90306192887b018201620c9c4c1065e113a060c03f0086212a051c07301d60304051402b8fce00ac0c943fb8eb21e3a069c0d30ec50f9e0b98299109e1f9a1f2c36509d505de0bb819487c3047c46187c887bf000c4104065802e01cc03243d383b2029c49743cf87ca108a1e6c325068e012c3f44063884e08ca015c02b00c50f0e18087ac836f05cc0db437985621caa1b1c2550e210b6e06a878e846f09541248236818f031c0608016846f094435f414d83b608da00cc7390e9e1e0c39287730f66053400c42cf81120ca44178348857b0e5c41d8330844707b43b9412182e60a9409041ab8e8a0d22039c07100e5069e0f0892c81a7034c3aa416b820a023204fc4cb027a13d2046c379011a19ac0b58035019e069c15383ff0dd2088c3dd84b90d9d02360b582cf019e00d444b808d0446069c153817304fe0df404f81aa82d705ac01a42718612080a039c073002d08061e883cf040108fe37484190d9d069e0e781a6844707540e986848433088c1fc8430834f075434e416b838a07543584139823e1a42067c0cf006a0af40678035020619dc0d386f902d6074c34588350271069e06680cf043100060d380008437069c1b140cf86f20b6c1e18035043608fc08183cd019a0f7c3ec8271121611ec24184f1110e0f2c1938859019d08fe01a821b047e0f4a1efc9250ded0f4e49286ba879b249433a421b820600d4317821b0cb222f432084b90c8e20d41e6421b843600d21e6c1d30c65086e066821a878700d416d864d124a1b9216dc10502020b6c33586df07661b941e380cd0dd212e43d687b10d9e0ee43dd836686f3075401a42db847e1ac215ec1d50dcd09c643881570d4d08fe0e28034843707143204219806a071435e4209848222e2097c259025d05ae33b88bd0d7904e625c86da819f12e434b4075854e0b6201ac0750b7a033c3078035039a05aa01ac0750b7a00d431281390c4604042d380cf0c1e0acc1a6896b00fa17e209cc6250272169c01a80cf0c1e07342ee828905660d3446282090bf20b143e687cb01d20ff41e280a500ce224441c85cd037a17b2104c239019e183c0e685dd118a094c12085f90b9a18140cec29f023e076c104413980ea04042de403580ea16f409c81030c1e00d4312801505b500d603a85bd06f201d42de81030c1e0b6c03a85bd0272040c3078287038617b41678173054e0f4c12a84ab11f213cc1ed885d0832023444b8605006a06d209cc0750b7a0de431180cf0c1e07342ee819d0c4a01d409c85bc833b0acc0e685dd00ea16f40ce84f7057a115c2f6811d87b60472067c075020616f204fc09f019d05ae2ee813991820f7a067c049019d01d610c860f027205ac15383e100e9086603a812d02d704e403a821902d6169a10cc623027201d410c860f033a070c25685ed03a20fac2e68927129e181210cc623027201d414c82c711ba105430b83b3033a13643f68438833b0a541e1416b879a0fea09cc5dd00ea06ec06685ec825f0a5c0ed820d064d01d610c85ed027201d430782190bda18940b584ab025e17e415f872a80eb04bc2fc82190bda189415f81bf10d2173427b84f909f612842458889033a067c13885a700ea18140ec823f0832086a138c299051a09c40ec84030c0904be10c85ed025e04e60dd85dc825f08642f68625037e070c1ee85cd0c1e233c05a83e704be076c16088ef025e213409c882687cf02dc30242198c4a086408283e687f70414307415b83b6096c0ad43ed8512129424088a6843308641f3c3ed0c1d0b6e0e685dc84330b6c2d385f904320fea16dc5a70826188c14e82c307ce0b6a209c7d90bba072425c85cd106a18121fdc5dd0bf203dc30288350392173210cc2c302e606c430e847904310f9e12c83e687db07342ee81c30bda07442e687bb07cf12e430243cd854a0f3431183e187fe0f7e0e185ec879b0a2412a8879095a0f0e27488630c390de608085a6864f121c27b889b11fa105405a812e85cb017c172834686270c94223844d0816002613980090786117a188c3df00110b8e12c807685c30a1c05e835f11090b7e19383fa85bb09ec07f423b870e0e140fb4217882e094421b41a7834e085c28a821705be160a0d3c10502060f841f3835906f2069c11d858b0a8204b4435858d078a0d8418941a785ba0b8c1708521079a14144358361078a069a11dc35905ba0b84035823b06210f9e29882df0a0108ee25e849904750f862c482df0a310f3610b85190a02) (ReplayFast.packedGroup 6 0x1a6408380a30e1d05160a287e30d5d051604b816b028a075436084a90d31051610a85d9028a17d20b5c14f095605ac491860a82d7025c0a784ab12461a640a784790292035c06f808d064a0d540f481730f76227415282bd11e2115a0a7c361057e121427988fd08aa1d0404cc0b5082a1fa404640978132121c47e80b509ee0d8415f874108aa219c20a841907b61fa4061808d006a025c35a81c706e21a1a04cc14f08f621dc06b84e903e205bc24584fb06c20afc3a0845502d6105404c416f8c3204140e586e0829f11ec43b80d709d207c40e6814f020a1b820a7c8fd016a037c46c80c3029e0aa40b5832508520d541388174829f1fa40b540f181020aec45480f1019e02dc40580c2828b12a4061413981be1a8207ec10501ad013e02780fd0dc5013e0a280d70de6013c36480a7051a0944081867301721f5c0c9895d04da11cc37a82eb12e2224a027c04f020619ca027c61b028a035c37980b902721a24027847108e6121423d88a104d20e0c377413981720d7c11f86b91152121c23d813900fa1bd209cc23f0d720aec12f88710e9a1a940528138828b03f408286e281fb075430d40fb84060fa42dd40f9849e091435f4029805221f206bc0d701f618aa06bc0f90c92168c06b8653053a03f432a84b903a6030c201863081f303f432a84b90186070c0e681d10c7e03e431d412b864a103c23688fa81af168c06b81cf0521035e07d80fd0caa18ac2d188bd0c7e035c32482c302e606c42738651123e190c1ba81238972030a07ec5a3019a071431f40fb81ae040c32440f98f7618c206bc1d50b45032e0ea85b88187180406181cf0d29030e06186cd01961b5c3008007038a1ab2065c0c30d9a032c082864481970a5430089050da5030e0ea8600817f210c177409381261b543794093882e106c36c4091912e02d410740898fca0f4a042c2d10516032a014c17f00521854034865080f700b41834047873220ca00cc019008e03ec0d5404781fa006600c8047010a022413d83290691011e00c81e7064500be03682df00d2192a00cc1fd005a0fcc42580c5064a006413b810301f201ec47984bb036a0ebc14f82a701ad00b64ab80310f81006603d8018805301b430a401981260314014810301f20c8c3a2871306160c2416e887b005e139401680310f82087c1d683a100321c941e187a6805f21ec1998957025600bc47983ad02dd00a604980c50052040c1324029812600a402380c501f20c8c3a2806106160c240be40478772017404980c5005209f40b98047020603e4389814f077602fc0a984e506a2199c19e814f0e9e1e0404885c4817f2044344890f0cf5024e18c80fe805300a407c884a80671d9c16d87568053040c203827f09a20c8c3a280ff0616207c05f80c3002e24e41fc807b0866051421683e5074200cc0cc802903360cca014c029024601740a7815301261722091c1230f7d066645a83ae806700b40198199075d10ce26888af0369102e43686e2880f01f413f81fd1272212a1f5c2a5086501b6035806d052105de14f819502ee0642189c25b10b508263cb819880030a5410483610001004614f801084130d841bf418184a21f5a087c35f041100261928313021e0d54083800903010f9e20b83a887c302ec0ff43a985661e920ffc1ff069a126a1a1c40101e9027e164809e85b3224c202832510d60d54007842906860d2a07ac289067e111407a84ac83af075c16c86e880030f1c000437d82020a461488629020618e40ea859885231664148863d038a033431a4291875218e425c86370c760ecc2cc88bd00a218d441a805d07721c72086c86b106103d61a6885280370f1c3ed4001852a0efc3ed880f09ce006c242810d01e6000407a427584ea23aa06ac2c908520352071c29101c50d0e1a181fc85030afc1b081a109ee121c44d80f3082a12f20c0c3c1030108761be831f124d083e12881fe824b10440ed825b024a0874107828111e90f461c287c486df105c15f845886830acc42841ad882e06b219ac21709ae136427982eb10be1152198c0df0b6d0ba649885b6840b200c1f5820485cb1ff40b54205840a0ba216fc93d0d350b6620b841b0da105d619a81750661075e22881d684330b94226420584fa08620c3c1870e6e1dc2101c2030c5a197a0cdc2050335053624b860c827b0b2409d814c81ab04f40a640d381a60352091c12311c50aae20a84e2847f0a5c22f423190ee11fa06cc2990805035e1b7890281a7034c06c80d70ea50356383871501aa1c1210ec125127d075e20b823e835b106c304411583ae08c2065c1150359012e02580ca83ef0f4420581f683ff029c06d81ff0935044e089845483ff0d0423841f9880e0b7a0f3c30b05b9043e192846a817b0d7c12180bd083608741358444821b043408784a2822f0a8c16c402b823e1f241f088ab12a500460ed8210800f224c435838d053a0b0c0b98117125a07fc08281f904020aac3ef802b026e079c003801107cd026604c81fc886f0a9c1e88387089d069e0b982c9034d05de0bb827d086d130e05a84270fd1022e1be8121011512f605a87e889330a7c24c44a78172126e2538844869f126c4224341869e0d0225bc1d50bb512be15d89368937029c128849a894f029c24d44a5817602e433243af875e2202027c04f11a1127e05d80b90b69)))) (q (q (ReplayFast.packedGroup 6 0x5a4248839d010600ec02a86fd063e1c82023c03b05e9000e0af831d0636000c11d8437000a055a001c31d02be0c6c077816907160e241c2838706f6051c023800302af06bc20983ae808f0c5418d831d035e08e438b815700a21c3438f87210dfa1c8c023870882af17bc2f3810105ca0a243de85b08007000c4ab84be82a70d5c0a4c40105f1037625b869a81a307342ed405384ae014c06e406181a201841a44145818a10e208fc11f02ed00ae1ea802a82731c943d380e70f59048e08e833e81d703ac06940f981f21a0c11e867e8213075407b404782120e6402383bd0926125410d8806823b053c255411580a61c72089c75f0f120cec3c6410d820a0a4207fc201032903de07b85c7037e179a07bc1d3038a19e2079c35d07cd00a6181802881df0bb401440e7860200a2072c2ff0051038e17e802881af0bcc01440c5876600a2061c24d068502fe1e2810c808f00dc02340ad84a6092c120867c812f023409680ce8127029c05b834f069a2072048c08d10d6033a028c0510051022612a849c810309543064077835a00d2029c0530051013e0a98028805b0d7c1b7402980ee020406b804f005200b43708295120a00a4027860a80ef013c01486dc805b00a4027802d0dc6025c00a811c805b013c014802d0d8201f404986e0805b025c027802901121b840f4807707fa02040488325005a05d443f82cf04e603fa048c04f0052025c04080d70c161b7c1ae8417012203ba044c40100ef013c01480770dc2114404b80ad064a0d5405f812b08161b0404b80ad064a0d5405f80c30102035c044834d0572044a05fc0c509a20c8442540ad8052013c03b86e10102035c36f807d0d820a340538251082e0d7419a4097809e0204083409380520204027860b0dba249406b407780520204027860b111a02b406b404f8206039c027812d012601dc2fa861b01ee037c061805785b200d2027c0e7112604b4435809300ee020420280570402013c17b81fd109610a41ec83d7017e10c202bc07701ce015c0dc812d117a1a9202bc0e7025a024c03b808101ae015c05386c9012e1b0a02bc0570102035c07280e30d66001c34f404f8102035c02782bf012e1b0c37580f1814e0602073c0570102035c0738909108a0d6437640e7812617d4049808101ae015c36381570d85024e3ff808101ae015c04980a5098a01f430c80e50dd9024e03b80c3056e024c073807d019e228c24584fb10a2013a073c093064a0ccc3e080f111e60eac073884a81e30c9419987e901cf0f6405f409381261f0420883108127237414b88190812077c1fb821109ca0cda03bc0930ce2015c04080d71212198c14b888f00ce039c33082c30b72216432e807702e61f9c0fa819081cf07142dc4093812601f4331409380ae020406b884506b219b202bc0e700ae040c049866280af015c09680e708f213cc24280930d9223f444d8895016a10543f486c4812701f402bc10308f2121402b80930ce2033435b80f10c31024e081848309e2024c04080d7077e19b2049c48309e2020406b87c300ae11e42428093019e24a406683bf0d65024e1fe805708fa11d440587c10186029412480b701b5015e24184f10102035c0918057077e1bba02bc48309e2020406b81230f860ff408180e708fa11d4079866301261f0405285b900ae08fc12f81150cc206e432e405780ae196a049c10301ce048c07986630ffe024a079c0e708f2121423d808101ae225414080f30d89048e37a810301ce11ec36380f30ce1045608f871881cf04e423e846308ea020406b81450246224c1fe80e707a6030a073c13908fa11d40a28123025a013c232889307fa040c0a482bf0582020406b828d08c611e424280a704a222540f9826f022a097434381c901cd052610b866e828b120c27880810f9e035a091c08101ae1bc40c980b9024504e623e84630272030c0f4808101ae0f4c1fe832500f621fc1b483650fd2212c49d842c8273202c24184f108f2020406b813911be1f3c16c86f48273020406b81030f9e0b643384123820619c2079c4b901e5047634c81cf0c1503f60ec80b7034903ce19380c2810300a4082860b010203be0e286ae810300a40828081019a1b8a040c10500520404334802901021b72014c7e303aa00a4066861a8197096c0ce409985661cac25584f304960b541b081eb11360264222402983a200a40ea85c880530acc07780f30186090c20c80cb01ae0a1c4a783a909560d3427981d501d20ad422985b9005204742f440cb820203bc06540f381de1f8c07980d70202032a079c0ef01960b544908935011903be25c80c30fc61eec1b082b30592056c09980fd01de12ac24284f3122a03cc44d827d11b503f612681cd0d1d024e049800d085e134c3b440ef90f2248c142868e812f03f4040809701ce0c9444f847901dd03f6040809702461864073828101f9048e45e8081012e048c351892501f9048e04080970246039c192889f08f2051409c814901f9051614c82e304b2081c3ea86b70162055c06b41398d5620d40e9868081df01f408280d706b2211434785f5000e071435540e781be033c01a8139000e22f435a40818246025c0a784ab028a020449188bd0c1502060a78479010217642fa860b037a172418980a50162039c06b408181de02044238415082e02341e681c10d82) (q (ReplayFast.packedGroup 6 0xae4470403b820616d2000c02d052a218c27384f308a20f6c1ee80010102021401a8077085e107401d85e511ca16d2042c00107ba00b414a886309de119c1e3835901c2040c3ed880f128a16c4052806705321f9c0b982c3108a06442d987c103f60632040c00107ba00b41e3810300eb01d42d8407f84a2052203ac7db014e1202000c02d057e0002016c07f0c1a020431082c7005a16ec03a835f006a24ec05e80c1027101d601685bb00ea17dc03f860d020a16940408621025a187c14b80850c06076c4058259006a08342438929019a17aa042c07f0c1a020431081050b4a04b430f802d0b76085405b8809090e06840068766810300b42dd80810c3e021425c8602810b01d42fb807f0c1a04142d2802d025e16ea040c07500fa17da03fc2d50102021403f85a5005a16ec14382d5023a21e2042c621010a01d42fb82cd022e187c03f85a5039a176c06581d10b95021603f85a500ea17dc01685bb0c06090c1708035010a01f430f408580fe1694143802d0b7621e40d084ac80ff01d42fb802d0b76095404b86210972180c03f84ab10f20a14056407f80ea17dc12a80970c42026430f802d0b7612e430181db01be00d41b082a1090a13cc47e888910ba219c05a807f082a0f6c0fc808502f2117409e817b01aa027c05482470722054204cc02d0b760b54091409780ea17dc150802d0b76035c30183770c3e246c405803480eb01d4306802d0b76025c2d280990c42035c30182cd07c6187c48d80c3098600d204bc02d0b7601d430682b110e6187c1bc84ab029e188407080f1001200d203ac02d0b7604142d280a70126242c301861f025a188415f818100ad00b608181010c1a1694016860300ea188405f861f044e034203ac10301021834159802d0c0604042d2828700ea17dc4b5834d075210540ee8917011901d608085a50206183404b81030c1a04042d280810c3e0d6c15982870f960b1405283fd0f8203cc067402d82021694081860d005a188403a861f12960fb4256835d034200d203ac0750bee040c306802d0c4204042d28097924204ac01a40758206183401686210202169412082ad050e25ac1a68419075100b616980dd039a176c03a861f129e12b40d0802d012d03762d280dd020216ea06ec5a501af035c30f828901ba043c04b40dd81ae187c16a821506c602dc07a80c307fa0b9c2fb40d787c60b44042402d817e180c156824110e600b42fb40bf921617dc0e680ad8bb612a4042c1c30bd500b60e685db06b60a5405d82ad08360f244ae87cd01d205b41fe80a5078a019c1da83810b9500ae12f802a801f020c2eb802d006a003c2ef873504aa02142f082b305ae12ac256814f03420df42d740859016175445384ad09d2218c2ed400f810600b401a800f0109026608e8922810b175c03e85d3052200242f082b3060a176a007c0830bae00b401a82a9052606cc1c6832500fa1014080821906aa174c23085af001e108c04c85e0810700b401a80830bbe040c2d7812d0bc212e416c85d4810700b401a80ad064a10f404185e1100a237420f818f10ea20c43d84083820a0a04148402d8106175c08180830bae00b42e983390b5e02e40428766817b0c3c00183b8810b1ffc0064083817a177c041891b0b5d020e05f80bd0106174c2ef810105220d6c06b84ef09e2119c234894f038607442ea85d10b86112c09981250842109404240d78522177c4188886817b020c2e982a3017a17541bb80bf8bc20d0427d848b017e1bec2d740bf8202248414840bd8106174c05e85af017e17841a084fd08d2035c4a7829081af02f408085ae817f0b4c08b40838506020c08088c90b5d020e12682910106175420d83e0805b094405f80d70bbe04b408185e1005a16ba06bc251017e035c2f0810511ba0aac14840d784a220fc08640bf87fa100444985de815b040c2d74083852224842f0824d014e1cb42d78899082a07fc05a81ee80df187c2d4806f0bbd011e1dc8003102900ee05f83670f5d00de05680f88043074407b4003870a1ec401b83870716000c010838508921c643cd83cb04461e3a01bc3870f6900861c287b1071205d404a803b0106054c1c38389071605d40a381610f061dcc01b8021128e1234248810b029608543d58957117500ee1c58083028e0fc401d8493091e008439f831f0ee900ee0418153071605d41f8803b063e055c3ba88370826037439e403b8716051c3a5873f01ca008437f848d02c212d43a1803b0296011c3a8408382a60e1c1c28389071605d41bd81470f461dbc0f68185023212341f884910f42020c18f874881071e640a3844712ae033c06b80830efe058404a404786ca0da4098881b008d055e3d480e50e51054e001838b07120e143c3879102a6058438a80e50f160c6c1f8879282a70fc43c9831b063e054a06ec30d031203720a9c78b0efa1db44a3874681df084c40640958e4a055c3ce4003870a05a40b5817700060254393400382ee05ac077815f070a0c6c00181a3033e1e12001c0ef063a057c18d81af02b608e41c383b10bd6000c12f88930bc6054c2f7417781de05d61f8816f86361eca0b5c0ef063a1d3a0adc389070a1e7c1c480ef07e21032077c3890f3a03bc0abc0e50f4d03be0b4871b02be05a40ab80ef0e19055e0b4838b091a1c240b48385028e008438f40ef828e) (ReplayFast.packedGroup 6 0x16a42cb8893053a12e41fe859f0582003426b80c50fda10ea006c005090a23f4004c0b500150006002802d087a00041ab800900ea1672004c00508a210f402480df006a000425c859f005a0d5c1e3829704b2076c193847b09d210fc01d83fd0416049c03d400580220014004800d0c4e040c2e081050b56009c02b4011800a002400686270206170430481050b56024c03e85fc801b0024006810300460082006c005005a0d5c00480c500fe007a002c009001a04b4066800501b200442e783b500be017408a401180120034066800501b2004c402812d00220f441c7805d0051004601683c70f61001600488dd001a109c01a8105025a00b4041883106ce001400881f10e76139c0aa8485020624a407d4011800a0d9c418804f0e750036004805f018a040c40280610019002600786130022003c03e80cd0bce02240048035001e01f42f9802d002e16841ac84a7037616dc00a85d6802f003c03e85f311ee0f8c2db82cd129a17fa004c00902020f3c0184011801e184401680110b420efc2778467078e041c485880f0036053446085f300ce029408f801c8023004406683ae80230a94008801705ca02c422b4017801e004404681010b6e00b430883570be6005c044828f0fc2179c273880b01fa17fa008c00f020216dc016861106ae00442f980170fc2179c25784e68023003c080802d0c220d5c1e3870f01620094243848909d21284431843f04d209ac1fe808f0bfe050c0c58010804b003c2db82e9125212a42f3400f818a1eb4001836500720e8c0128033077220940b2809506a2003a019c2550f1d009612a878f06da0f9401c83a5073e0e8c1d08023006a0b5403e845b0f6e00941318033082e12cc38b85f0807303143d64033924e2522018c325020e0d54154829307820aba011c325018a008c3d64027912601f41fe85fd014e009a006c035001a127c3b2402f805e0134016402784a2060405c826900b500963d3806d0f6d0086006800a803f1ffc2fe401d8212008402280f68017007c00580310ece01740a3802502c6057401b831b008620843d687390ee6007424684910f661e0c01c8054804b007c0058031006600942668036803f00c402e8169006600c402e8167004a1334115846f001600c43d3879d0ee61e0c3a784b102fe060c03c8738801700c444180270ece01742678059028e002c02080c109ca0bbc04880bb07261ec43d387830ee604c43da8493091e046c00f873907361d5a018c06300520a6c01880290e4a1eb407387a709821ec41f7816e80c701bc178809505360cbc425806300da01c601587b680df00f43d3406d86761d9a032c0271045018e0468893019d00860a3802080c30c5c3fe405f8056011c22d405b81b609b423b404f80de013c03680690cad013e037806d0d51013622085a0801f065400740378f4e00dc3ce404b84ae0562024c5c10b7e00042cb400f830e003a022c1c30b8900f61d18002806f038c3d64023800600ac0a04017820205cc1528105002e013c01b8023007a03b403980450592078413f404584c20034075403d806e021c1144037808a041400b803d027600dc1308049009a013c1528101011a012c02f8112808b00f40208049020a005c09d8261054a040402280ec809f005c01e8105054a040402780ed07d6016c030813b00920984022406180e6028c1948060809f00f4027804d0092212a027c0ab00e6005c15280af009d01161fa80d2802f00f409b81350266048408282a502e6040411b8263019a005c031835304fe06a4032832901420cac21a804480c700f40668133020204140908135026e018c457842f11e601c41a48817019101c6066803d026610bc082826302420d1426688e880c7098c11b8063001a1fd41a384cd07f5018e1a58044802f033401e8133020a098c11b8137026a0a940b9810104f2088403187f9010e005a031c2a5020203b403981e5085a1fa4022c045011900f601e810504c608dc3c7405f813a06da022c045085e003402f876103aa129202fc1d503ad012e046800d085e044a022c1ad093e1d8201ec04b007a069c045403d8096069c1648173125a0a9401e805f01da01cc022817080bf012c08281a702e60b2415281e3020222740fb812902e60fd402f403d913a012c15281a702e60b240f181f7025200f402fc11101fd00f6040804b020a099c119817305920a94031803d00be06d2031c2a501d603b2025c04b020a087413382a501da01c41f58077010a031c0314085854a012c076810507d601c410e826700ee06dc04280d3007a0812042c225113101de0b982c903c609fc0f0808500ee20a40b84077859208cc069842b007a01da042c0c700ba034a040c10502020fd2025c21d015e012a03bc3a70369013e0b9884f032d012e082826702e60b2415281e302020fd40258233045a07841b583a700ee06541cb8395009d01de1d383730f8a0e3c027c957019a10aa025c2c90772026c09f810502020fd40b98077009620a402781b5062e0cb203bc2a5064a0af41044075818a01fa001c3b900060eda00bc121026a005a01dc00f046200b2014c7250f3a00a43d6402b8772000c3ee4001852a00b41ac83c70002110c01d810300ea00b41ac8295078e000422181030376003c0df85ad0056242c2d9403b805a0d6414a83c70886218c27384f30076))) (q (ReplayFast.packedGroup 3 0x20940b382cb045e208413a400f81de002a000c051000100360348000801301ac000400783aa0002002c00100a2002c07787248003008c0008005001e00d400385a102020cc2003c00f000200d400385f3005a0d6400580b5069d001e070800506ba003c0008417005a01f430883c7052a0efc407837f09da019c01785e708ca12640258144800300140818451020a001c024800d0002002400284b90c0e00b41ac80b3069e17bc17185fa800f00b40068359000e002c05a834f00fa16ca003c00d000a0d8415f802d001602d447e80b3090e1224245847b08ea13ec43b84550106001c1ff805301b21712006c001000a) (q (ReplayFast.packedGroup 2 0xc01180010e4a0b4c05e8065116e00dc17d82351165000e0008003011a0304392400380060024003864f082e01c401c400982020016011800480070004392800b000203841ef80390e72000c004400b807225cc01e8047003100260708009001a12dc017400380060e9401583b900161c940778865007e) (ReplayFast.packedGroup 0 0x439280030182003a001c103000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13840 : (runProg 6 (evenMask 217) (s13840,get4 s13840 0) p13840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h44 h56 h60 h64 h72 h76 h80 h103 h104 h106 h112 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u112 (R u104 (R u103 Z2058 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2061 103) 104) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u108 := (R u112 (R u104 (R u80 Z2479 80) 104) 112)
  have u128 := (R u112 (R u104 (R u80 Z2481 80) 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s13840 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1346,(R u60 Z2959 60),(R (R Z4839 u72 72) u100 100)⟩,⟨Z308,Z1500,Z3456,(R Z5342 u100 100)⟩,⟨(R u112 (R u80 Z807 80) 112),Z1828,(R Z3979 u72 72),Z6750⟩,⟨(R u24 Z1096 24),(R u49 Z2531 49),Z4510,(R (R Z7614 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z45 1),Z1400,Z3038,(R (R Z4875 u72 72) u102 102)⟩,⟨(R u65 Z447 65),(R u93 Z1532 93),Z3575,(R Z5467 u100 100)⟩,⟨Z921,(R u103 Z2016 103),(R Z4043 u72 72),(R (R Z6865 u44 44) u108 108)⟩,⟨(R u24 Z1155 24),(R u113 Z2603 113),(R Z4757 u72 72),(R (R Z7765 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z117 65),(R u12 Z1419 12),(R (R Z3181 u61 61) u64 64),Z5109⟩,⟨Z554,(R u93 Z1580 93),Z3677,(R Z5598 u100 100)⟩,⟨Z983,(R Z2212 u44 44),(R Z4215 u100 100),(R (R Z7100 u44 44) u108 108)⟩,⟨(R u24 Z1209 24),(R u113 Z2713 113),(R Z4783 u72 72),(R u24 Z1209 24)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1460 u76 76),(R (R Z3263 u111 111) u125 125),(R Z5225 u100 100)⟩,⟨Z671,(R u49 (R u1 Z1678 1) 49),Z3864,(R Z5715 u100 100)⟩,⟨Z1025,(R u45 Z2398 45),Z4362,Z7351⟩,⟨(R u93 Z1292 93),Z2828,(R Z4812 u72 72),(R u93 Z1292 93)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1354,(R u106 Z2982 106),(R Z4848 u72 72)⟩,⟨(R u103 Z344 103),(R u29 Z1504 29),Z3463,(R Z5381 u100 100)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 (R u103 Z1911 103) 109),(R Z3991 u72 72),(R (R Z6799 u44 44) u108 108)⟩,⟨Z1114,(R u113 Z2551 113),(R (R Z4555 u100 100) u102 102),(R (R Z7698 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z66 65),Z1404,Z3045,Z5058⟩,⟨Z491,(R u93 Z1536 93),Z3613,(R Z5479 u102 102)⟩,⟨Z933,(R u109 Z2122 109),Z4130,(R (R Z6880 u64 64) u128 128)⟩,⟨Z1191,(R u113 Z2613 113),(R Z4766 u72 72),(R (R Z7793 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z128 65),(R u60 (R u12 Z1423 12) 60),(R (R Z3206 u125 125) u128 128),(R Z5138 u100 100)⟩,⟨(R Z559 u76 76),(R u93 Z1590 93),Z3722,(R Z5616 u100 100)⟩,⟨(R u24 Z990 24),(R (R Z2237 u108 108) u111 111),Z4258,(R (R Z7136 u64 64) u128 128)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R u56 Z2749 56),(R (R Z4789 u72 72) u100 100),(R u56 (R u24 Z1214 24) 56)⟩⟩,⟨⟨Z261,(R u29 Z1468 29),Z3339,(R Z5258 u100 100)⟩,⟨(R (R Z695 u13 13) u16 16),(R u113 (R u65 Z1704 65) 113),Z3874,Z5742⟩,⟨Z1035,(R u113 Z2508 113),Z4378,(R (R Z7397 u64 64) u128 128)⟩,⟨Z1307,(R u103 Z2832 103),(R (R Z4816 u72 72) u100 100),Z1307⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1358,(R u106 Z2992 106),(R Z4857 u72 72)⟩,⟨Z354,(R u29 Z1508 29),Z3498,(R Z5434 u102 102)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1946 u40 40),(R Z4002 u72 72),(R (R Z6832 u44 44) u108 108)⟩,⟨(R Z1142 u88 88),(R u113 Z2555 113),(R Z4614 u102 102),(R (R Z7726 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z70 65),Z1409,(R Z3049 u124 124),(R Z5078 u100 100)⟩,⟨(R u106 Z504 106),(R u29 Z1556 29),Z3619,Z5536⟩,⟨Z960,(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z4151 u100 100),(R (R Z6910 u44 44) u108 108)⟩,⟨(R Z1198 u88 88),Z2628,(R Z4770 u72 72),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z159 12),(R u60 (R u12 Z1429 12) 60),Z3211,(R (R Z5148 u100 100) u102 102)⟩,⟨(R Z563 u76 76),(R u93 Z1594 93),Z3774,Z5662⟩,⟨(R u24 Z995 24),(R (R u45 (R Z2312 u13 13) 45) u61 61),Z4310,(R (R Z7172 u64 64) u128 128)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z2778,(R Z4799 u72 72),(R u56 (R u24 Z1219 24) 56)⟩⟩,⟨⟨Z281,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3432,(R Z5275 u100 100)⟩,⟨(R (R Z745 u13 13) u16 16),Z1765,Z3879,(R Z5777 u100 100)⟩,⟨(R u29 Z1044 29),(R u113 Z2514 113),Z4422,(R (R Z7547 u44 44) u108 108)⟩,⟨Z1329,(R u56 (R u24 Z2844 24) 56),(R Z4825 u72 72),Z1329⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1381,(R u60 Z3006 60),(R (R Z4866 u72 72) u100 100)⟩,⟨(R u1 Z408 1),(R u93 Z1528 93),Z3566,(R Z5454 u100 100)⟩,⟨Z905,(R u104 (R u103 Z2007 103) 104),(R (R Z4015 u72 72) u102 102),(R (R Z6849 u44 44) u108 108)⟩,⟨Z1146,(R u49 Z2588 49),(R Z4753 u72 72),(R (R Z7740 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z102 1),Z1413,(R (R u60 (R Z3077 u44 44) 60) u64 64),Z5091⟩,⟨(R u12 Z519 12),(R u29 Z1566 29),Z3654,(R Z5550 u100 100)⟩,⟨Z971,Z2189,Z4199,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128)⟩,⟨(R u24 Z1204 24),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z4774 u72 72) u100 100),(R u24 Z1204 24)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z1440,(R Z3237 u61 61),Z5182⟩,⟨(R u12 Z579 12),(R u80 Z1644 80),Z3859,(R Z5671 u100 100)⟩,⟨(R u24 Z1007 24),(R u45 Z2338 45),Z4322,(R (R Z7291 u64 64) u128 128)⟩,⟨(R u29 Z1255 29),(R (R Z2786 u102 102) u120 120),(R (R Z4803 u72 72) u100 100),(R u29 Z1255 29)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R u93 Z1489 93),Z3451,Z5329⟩,⟨(R u80 Z755 80),(R u103 Z1809 103),Z3883,Z5862⟩,⟨(R u93 Z1082 93),(R u113 Z2521 113),Z4466,Z7582⟩,⟨Z1337,(R u113 Z2934 113),(R Z4832 u72 72),Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1349,(R u60 Z2961 60),(R (R Z4840 u72 72) u102 102)⟩,⟨(R Z323 u39 39),(R u29 Z1501 29),Z3458,Z5352⟩,⟨(R u112 (R u80 Z813 80) 112),Z1834,(R Z3982 u72 72),Z6751⟩,⟨(R u24 Z1107 24),(R u49 Z2532 49),(R Z4515 u100 100),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z62 65),Z1401,Z3042,(R Z4892 u72 72)⟩,⟨(R Z455 u77 77),(R u93 Z1533 93),Z3589,(R Z5471 u100 100)⟩,⟨Z923,(R (R u103 Z2029 103) u111 111),(R Z4046 u72 72),(R (R Z6866 u44 44) u108 108)⟩,⟨(R u24 Z1158 24),(R u113 Z2604 113),(R (R Z4758 u72 72) u100 100),(R (R Z7767 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z118 65),(R u60 Z1420 60),(R (R Z3182 u61 61) u64 64),(R Z5117 u100 100)⟩,⟨Z556,(R u93 Z1581 93),Z3679,(R (R Z5608 u100 100) u102 102)⟩,⟨Z986,Z2230,Z4246,(R (R Z7106 u64 64) u128 128)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R u113 Z2719 113),(R Z4784 u72 72),(R u56 (R u24 Z1210 24) 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1462 u76 76) u124 124),Z3321,(R Z5237 u100 100)⟩,⟨(R (R Z692 u13 13) u16 16),(R u49 (R u1 Z1679 1) 49),Z3866,(R Z5716 u100 100)⟩,⟨Z1029,(R u49 Z2505 49),Z4366,(R (R Z7352 u64 64) u128 128)⟩,⟨(R u93 Z1293 93),(R u103 Z2829 103),(R Z4813 u72 72),(R u93 Z1293 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1355,(R u106 Z2989 106),(R (R Z4849 u72 72) u100 100)⟩,⟨(R u103 Z345 103),(R u29 Z1505 29),Z3465,Z5406⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 (R u103 Z1912 103) 109),(R Z3994 u72 72),Z6807⟩,⟨Z1127,(R u113 Z2552 113),(R Z4583 u100 100),(R (R Z7704 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z67 65),Z1406,(R Z3046 u124 124),(R Z5063 u100 100)⟩,⟨(R u106 Z492 106),Z1553,Z3614,(R Z5511 u100 100)⟩,⟨Z941,(R u109 Z2128 109),Z4138,(R (R Z6894 u44 44) u108 108)⟩,⟨(R Z1195 u88 88),(R u113 Z2615 113),(R Z4767 u72 72),(R (R Z7796 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z129 65),(R u12 Z1425 12),(R (R (R Z3207 u110 110) u125 125) u128 128),(R Z5139 u102 102)⟩,⟨(R Z560 u76 76),(R u93 Z1591 93),Z3735,(R Z5623 u102 102)⟩,⟨Z991,(R (R Z2238 u108 108) u111 111),Z4262,(R (R Z7144 u64 64) u128 128)⟩,⟨(R u24 Z1215 24),(R u56 Z2750 56),(R (R Z4790 u72 72) u102 102),(R u24 Z1215 24)⟩⟩,⟨⟨Z262,(R u29 Z1469 29),Z3341,Z5262⟩,⟨(R u80 Z708 80),(R u113 (R u65 Z1705 65) 113),Z3875,(R (R Z5755 u100 100) u102 102)⟩,⟨(R Z1036 u88 88),(R u113 Z2510 113),(R Z4383 u100 100),Z7520⟩,⟨Z1321,(R u103 Z2833 103),(R (R Z4817 u72 72) u102 102),Z1321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1359,(R Z2994 u124 124),(R Z4858 u72 72)⟩,⟨(R u24 Z356 24),(R u29 Z1509 29),Z3500,Z5441⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z1948 u40 40),(R Z4006 u72 72),Z6833⟩,⟨(R Z1143 u88 88),(R u113 Z2556 113),Z4686,(R (R Z7729 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),Z1410,(R Z3050 u124 124),Z5082⟩,⟨(R Z506 u76 76),(R u29 Z1557 29),Z3620,(R (R Z5542 u100 100) u102 102)⟩,⟨Z967,(R (R (R u106 Z2184 106) u108 108) u110 110),Z4190,(R (R Z6952 u44 44) u108 108)⟩,⟨(R Z1199 u88 88),(R u60 (R u56 Z2645 56) 60),(R Z4771 u72 72),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z161 12),(R u12 Z1430 12),(R (R Z3233 u61 61) u64 64),(R Z5155 u100 100)⟩,⟨(R u12 Z567 12),(R u93 Z1595 93),Z3830,(R (R Z5663 u100 100) u102 102)⟩,⟨(R u24 Z996 24),(R u109 Z2322 109),Z4314,(R (R Z7187 u64 64) u128 128)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z2781 u102 102) u120 120),(R Z4800 u72 72),(R u56 (R u24 Z1220 24) 56)⟩⟩,⟨⟨Z290,(R u93 Z1484 93),Z3433,(R Z5276 u100 100)⟩,⟨(R (R Z747 u13 13) u16 16),Z1773,Z3880,(R Z5778 u100 100)⟩,⟨(R u93 Z1070 93),(R u113 Z2515 113),Z4426,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1330,(R u113 Z2921 113),(R Z4827 u72 72),Z1330⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1382,(R u60 Z3009 60),(R (R Z4867 u72 72) u100 100)⟩,⟨(R u65 Z434 65),(R u93 Z1529 93),Z3569,(R Z5455 u102 102)⟩,⟨Z906,(R u104 (R u103 Z2009 103) 104),(R Z4026 u72 72),(R (R Z6855 u64 64) u128 128)⟩,⟨(R Z1147 u88 88),(R u49 Z2590 49),(R Z4754 u72 72),(R (R Z7748 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z104 1),Z1414,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z5092 u100 100)⟩,⟨(R u12 Z522 12),(R u29 Z1567 29),Z3656,(R Z5553 u102 102)⟩,⟨Z979,Z2209,Z4202,(R (R Z7030 u64 64) u128 128)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z4775 u72 72) u102 102),(R u56 (R u24 Z1205 24) 56)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z1441,(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z5198 u100 100)⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z1654 u88 88) u128 128),Z3860,Z5696⟩,⟨(R u24 Z1008 24),(R u45 Z2339 45),Z4323,Z7318⟩,⟨(R u93 Z1281 93),Z2787,(R (R Z4804 u72 72) u102 102),(R u93 Z1281 93)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R u93 Z1490 93),Z3452,(R Z5330 u100 100)⟩,⟨(R u80 Z756 80),(R Z1815 u100 100),Z3885,(R (R Z6724 u44 44) u108 108)⟩,⟨(R u93 Z1083 93),Z2522,Z4470,Z7586⟩,⟨Z1342,(R Z2942 u125 125),(R Z4836 u72 72),Z1342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1352,(R u106 Z2978 106),(R Z4843 u72 72)⟩,⟨(R u103 Z341 103),(R u29 Z1502 29),Z3460,Z5367⟩,⟨(R u112 (R u80 Z819 80) 112),(R (R Z1839 u40 40) u44 44),(R Z3983 u72 72),(R (R Z6763 u64 64) u128 128)⟩,⟨(R u24 Z1108 24),(R u113 Z2549 113),Z4546,Z7623⟩⟩,⟨⟨(R u65 Z63 65),Z1402,Z3043,(R Z4893 u72 72)⟩,⟨Z459,(R u93 Z1534 93),Z3591,(R Z5472 u100 100)⟩,⟨Z924,(R u109 (R u106 Z2110 106) 109),(R Z4047 u72 72),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1160,(R u113 Z2605 113),(R (R Z4759 u72 72) u102 102),(R (R Z7776 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z125 65),(R u12 Z1421 12),(R Z3183 u61 61),(R Z5128 u100 100)⟩,⟨Z557,(R u93 Z1582 93),Z3716,(R Z5611 u100 100)⟩,⟨Z988,Z2235,Z4250,(R (R Z7121 u44 44) u108 108)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z2734,(R Z4785 u72 72),(R u56 (R u24 Z1211 24) 56)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z1464 u76 76) u124 124),Z3333,Z5247⟩,⟨(R (R Z693 u13 13) u16 16),(R u113 (R u65 Z1695 65) 113),Z3868,(R Z5719 u102 102)⟩,⟨Z1030,(R u113 Z2506 113),Z4370,(R (R Z7377 u44 44) u108 108)⟩,⟨(R u93 Z1299 93),(R u103 Z2830 103),(R Z4814 u72 72),(R u93 Z1299 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1356,Z2990,(R (R Z4850 u72 72) u102 102)⟩,⟨(R u103 Z346 103),(R u29 Z1506 29),Z3488,Z5420⟩,⟨(R u49 (R u1 Z849 1) 49),Z1943,(R Z3998 u72 72),(R (R Z6811 u44 44) u108 108)⟩,⟨Z1128,(R u113 Z2553 113),(R Z4587 u100 100),(R (R Z7716 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z68 65),Z1407,(R Z3047 u124 124),(R Z5064 u102 102)⟩,⟨Z502,(R u29 Z1554 29),Z3615,(R Z5522 u100 100)⟩,⟨Z957,(R u106 Z2171 106),Z4142,Z6903⟩,⟨(R Z1196 u88 88),(R u113 Z2616 113),(R Z4768 u72 72),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),(R u60 Z1426 60),(R (R (R Z3208 u110 110) u125 125) u128 128),Z5142⟩,⟨(R Z561 u76 76),(R u93 Z1592 93),Z3738,(R Z5653 u100 100)⟩,⟨Z992,(R u45 Z2297 45),Z4266,(R (R Z7154 u44 44) u108 108)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z2754,(R Z4793 u72 72),(R u56 (R u24 Z1216 24) 56)⟩⟩,⟨⟨Z263,(R u29 Z1473 29),Z3351,(R (R Z5268 u100 100) u102 102)⟩,⟨(R (R Z722 u77 77) u110 110),Z1725,Z3876,(R (R Z5759 u100 100) u102 102)⟩,⟨(R Z1037 u88 88),(R u113 Z2511 113),Z4414,(R (R Z7521 u64 64) u128 128)⟩,⟨Z1322,(R Z2835 u120 120),(R Z4820 u72 72),Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1360,Z2999,(R (R (R Z4859 u72 72) u100 100) u102 102)⟩,⟨(R u24 Z359 24),(R u29 Z1510 29),Z3506,(R Z5444 u100 100)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u104 (R u103 Z2004 103) 104),(R Z4007 u72 72),(R (R Z6838 u64 64) u128 128)⟩,⟨(R Z1144 u88 88),(R u113 Z2557 113),Z4730,(R (R Z7731 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z99 1),Z1411,Z3051,Z5088⟩,⟨Z512,(R u29 Z1564 29),Z3642,(R Z5545 u100 100)⟩,⟨Z968,(R (R (R u106 Z2185 106) u108 108) u110 110),Z4194,(R (R Z6985 u44 44) u108 108)⟩,⟨Z1200,(R u60 (R u56 Z2646 56) 60),(R Z4772 u72 72),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨Z164,(R u60 (R u12 Z1432 12) 60),(R (R Z3234 u61 61) u64 64),(R Z5156 u100 100)⟩,⟨(R u12 Z568 12),Z1606,Z3854,(R Z5666 u100 100)⟩,⟨(R u24 Z1002 24),(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),Z4318,(R (R Z7247 u64 64) u128 128)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z2783 u102 102) u120 120),(R Z4801 u72 72),(R u56 (R u24 Z1221 24) 56)⟩⟩,⟨⟨(R Z294 u72 72),(R u93 Z1485 93),Z3434,(R Z5279 u102 102)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z1791 u39 39),Z3881,(R Z5788 u100 100)⟩,⟨(R u93 Z1076 93),(R u113 Z2517 113),Z4446,(R (R Z7563 u64 64) u128 128)⟩,⟨Z1335,(R u113 Z2928 113),(R (R Z4828 u72 72) u100 100),Z1335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1383,Z3018,(R (R Z4870 u72 72) u102 102)⟩,⟨(R u65 Z440 65),(R u93 Z1530 93),Z3572,Z5458⟩,⟨Z907,(R u104 (R u103 Z2010 103) 104),(R Z4027 u72 72),(R (R Z6863 u44 44) u108 108)⟩,⟨(R u24 Z1151 24),(R u49 Z2591 49),(R Z4755 u72 72),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z115 65),(R u12 Z1416 12),Z3158,Z5101⟩,⟨Z531,(R u29 Z1568 29),Z3674,Z5575⟩,⟨Z980,(R Z2210 u44 44),Z4206,(R (R Z7033 u64 64) u128 128)⟩,⟨(R u24 Z1206 24),(R u49 Z2682 49),(R Z4778 u72 72),(R u24 Z1206 24)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z1444,(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z5212 u100 100)⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R u49 (R u1 Z1669 1) 49),Z3861,(R (R Z5708 u100 100) u102 102)⟩,⟨Z1023,(R u45 Z2394 45),Z4326,Z7330⟩,⟨(R u93 Z1286 93),(R u56 Z2796 56),(R Z4807 u72 72),(R u93 Z1286 93)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R u93 Z1493 93),Z3454,Z5340⟩,⟨(R u80 Z758 80),Z1821,Z3886,(R (R Z6741 u44 44) u108 108)⟩,⟨Z1091,(R u49 Z2526 49),Z4490,(R (R Z7587 u64 64) u128 128)⟩,⟨Z1343,Z2946,(R Z4837 u72 72),Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1353,Z2979,(R Z4847 u72 72)⟩,⟨(R u103 Z342 103),(R u29 Z1503 29),Z3462,(R Z5376 u100 100)⟩,⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z1840 u40 40) u44 44),(R Z3990 u72 72),(R (R Z6778 u64 64) u128 128)⟩,⟨(R u24 Z1111 24),(R u113 Z2550 113),Z4550,(R (R Z7696 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z65 65),Z1403,Z3044,(R Z4903 u72 72)⟩,⟨(R u12 Z471 12),(R u93 Z1535 93),Z3596,(R Z5475 u102 102)⟩,⟨Z927,(R u109 Z2121 109),Z4126,(R (R Z6877 u64 64) u128 128)⟩,⟨Z1167,(R u113 Z2612 113),(R Z4762 u72 72),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z126 65),(R u60 Z1422 60),(R (R (R Z3205 u110 110) u125 125) u128 128),Z5132⟩,⟨Z558,(R u93 Z1583 93),Z3718,(R Z5615 u100 100)⟩,⟨Z989,(R (R Z2236 u108 108) u111 111),Z4254,(R (R Z7127 u64 64) u128 128)⟩,⟨(R u24 Z1213 24),(R u56 Z2748 56),(R Z4788 u72 72),(R u24 Z1213 24)⟩⟩,⟨⟨Z247,(R (R Z1465 u76 76) u124 124),Z3337,(R Z5248 u100 100)⟩,⟨(R (R Z694 u13 13) u16 16),(R u113 (R u65 Z1701 65) 113),Z3873,Z5741⟩,⟨Z1031,(R u113 Z2507 113),Z4374,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1304,Z2831,(R Z4815 u72 72),Z1304⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1357,(R u106 Z2991 106),(R Z4853 u72 72)⟩,⟨(R Z347 u72 72),(R u29 Z1507 29),Z3489,(R Z5433 u100 100)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z1945 u40 40),(R Z3999 u72 72),Z6812⟩,⟨Z1139,(R u113 Z2554 113),(R Z4598 u102 102),(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z69 65),Z1408,(R Z3048 u124 124),Z5067⟩,⟨(R u106 Z503 106),(R u29 Z1555 29),Z3616,(R Z5532 u100 100)⟩,⟨Z959,(R u106 Z2182 106),Z4146,Z6906⟩,⟨(R Z1197 u88 88),(R u113 Z2617 113),(R Z4769 u72 72),(R (R Z7825 u44 44) u108 108)⟩⟩,⟨⟨(R u12 Z158 12),(R u12 Z1427 12),(R (R Z3209 u110 110) u125 125),Z5147⟩,⟨(R Z562 u76 76),(R u93 Z1593 93),Z3763,Z5657⟩,⟨(R u24 Z994 24),(R u45 Z2298 45),Z4306,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z2769,(R Z4797 u72 72),(R u56 (R u24 Z1217 24) 56)⟩⟩,⟨⟨Z267,(R u29 Z1477 29),Z3385,(R Z5271 u100 100)⟩,⟨Z724,(R (R Z1761 u100 100) u102 102),Z3878,(R (R Z5760 u100 100) u102 102)⟩,⟨Z1039,(R u113 Z2512 113),Z4418,(R (R Z7530 u64 64) u128 128)⟩,⟨Z1327,(R u56 Z2841 56),(R Z4824 u72 72),Z1327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1369,(R u60 Z3005 60),(R (R Z4862 u72 72) u100 100)⟩,⟨(R u24 Z365 24),(R u93 Z1527 93),Z3564,Z5448⟩,⟨(R u113 (R u65 Z876 65) 113),(R u104 (R u103 Z2006 103) 104),(R (R Z4011 u72 72) u100 100),(R (R Z6841 u44 44) u108 108)⟩,⟨(R Z1145 u88 88),(R u113 Z2558 113),(R Z4751 u72 72),(R (R Z7734 u44 44) u108 108)⟩⟩,⟨⟨(R u1 Z100 1),Z1412,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z5090⟩,⟨(R u12 Z518 12),(R u29 Z1565 29),Z3652,(R Z5549 u100 100)⟩,⟨Z969,(R (R u106 Z2187 106) u110 110),Z4198,(R (R Z7017 u44 44) u108 108)⟩,⟨(R u24 Z1202 24),(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4773 u72 72),(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R u60 (R u12 Z1433 12) 60),(R (R Z3235 u61 61) u64 64),(R Z5163 u102 102)⟩,⟨(R u12 Z573 12),(R (R Z1629 u16 16) u64 64),Z3858,(R Z5670 u100 100)⟩,⟨(R u24 Z1006 24),(R u45 Z2337 45),Z4319,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1254,(R (R Z2784 u102 102) u120 120),(R Z4802 u72 72),Z1254⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u93 Z1486 93),Z3437,Z5301⟩,⟨(R Z750 u13 13),(R u103 Z1808 103),Z3882,(R Z5806 u102 102)⟩,⟨(R u93 Z1077 93),(R u113 Z2519 113),Z4462,(R (R Z7565 u64 64) u128 128)⟩,⟨Z1336,(R u113 Z2933 113),(R (R Z4829 u72 72) u102 102),Z1336⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1393,Z3037,(R (R Z4874 u72 72) u102 102)⟩,⟨(R u65 Z446 65),(R u93 Z1531 93),Z3574,(R (R Z5464 u100 100) u102 102)⟩,⟨Z920,(R u104 (R u103 Z2013 103) 104),(R Z4042 u72 72),(R (R Z6864 u44 44) u108 108)⟩,⟨(R u24 Z1154 24),(R u113 Z2602 113),(R Z4756 u72 72),(R (R Z7762 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z116 65),(R u60 Z1417 60),(R (R Z3179 u61 61) u64 64),(R Z5105 u100 100)⟩,⟨Z551,(R u29 Z1569 29),Z3675,Z5587⟩,⟨Z981,(R Z2211 u44 44),Z4210,(R (R Z7094 u64 64) u128 128)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R u113 Z2708 113),(R Z4782 u72 72),(R u56 (R u24 Z1208 24) 56)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z1450,(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z5213 u102 102)⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R u49 (R u1 Z1675 1) 49),Z3862,(R Z5711 u100 100)⟩,⟨Z1024,(R u45 Z2395 45),Z4346,(R (R Z7346 u44 44) u108 108)⟩,⟨(R u93 Z1287 93),(R u103 Z2827 103),(R Z4811 u72 72),(R u93 Z1287 93)⟩⟩,⟨⟨Z300,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z3455,Z5341⟩,⟨(R (R Z776 u77 77) u111 111),Z1822,(R Z3978 u72 72),(R (R Z6747 u64 64) u128 128)⟩,⟨Z1095,(R u49 Z2529 49),Z4506,(R (R Z7596 u64 64) u128 128)⟩,⟨Z1345,(R u60 Z2950 60),(R Z4838 u72 72),Z1345⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13840 ok13840)
