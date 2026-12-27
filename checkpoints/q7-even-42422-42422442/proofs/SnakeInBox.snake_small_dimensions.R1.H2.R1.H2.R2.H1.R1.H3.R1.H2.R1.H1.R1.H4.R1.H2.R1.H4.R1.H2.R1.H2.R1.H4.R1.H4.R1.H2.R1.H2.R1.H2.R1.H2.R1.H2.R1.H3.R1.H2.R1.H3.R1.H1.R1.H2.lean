import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s27676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297596391964716) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169870) (lf 698139315229851656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352197) (lf 6789149493632830849036) (lf 14564352197) (lf 14564352197)) (lf 8389566517)) (node (node (lf 84122371432581) (lf 138553498501155) (lf 84122371432581) (lf 84122371432581)) (node (lf 93696104730989123407757334) (lf 1062934734143586324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 747680004737122326) (lf 2056415) (lf 2056415)) (lf 141304358887647)) (node (node (lf 12147925125) (lf 105564794454062) (lf 12147925125) (lf 12147925125)) (node (lf 8523341879) (lf 15570526256) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1098968476817162276) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 819750800901554310) (lf 1080987067414872108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 130857454231662) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497500845) (lf 127557845057584) (lf 130307497500845) (lf 130307497500845)) (lf 3195245))) (node (node (node (lf 1335435) (lf 1135002774548742190) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 138004279656456) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 7231862345302922264590) (lf 65426915254295) (lf 65426915254295)) (lf 69826975031351)) (node (node (lf 1155085) (lf 15033630864) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 90168208261156) (lf 3825655861) (lf 3825655861)) (node (lf 2072797) (lf 1153056754604359702) (lf 2072797) (lf 2072797)) (lf 141303419248833)) (node (node (lf 7896026202252887867526) (lf 918834389742878774) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 140750441922748) (lf 127555698122808) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040927463) (lf 1153055656032239652) (lf 16040927463) (lf 16040927463)) (lf 3408183)) (node (node (lf 1333096278577676296) (lf 1144037462332391470) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 15772262603) (lf 8707601867903835865096) (lf 15772262603) (lf 15772262603)) (node (lf 13503584177088541540398) (lf 140749837041720) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 1135007172595253302) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 882790748511567884) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1044953870335934478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7852466233)) (node (node (lf 1171471) (lf 963870385479794742) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 1130537657895387172) (lf 1564861) (lf 1564861)) (node (lf 1153045214564942040) (lf 90165322580004) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178761)) (node (node (lf 972878684850667656) (lf 1144024266716463176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953940561512599404548) (lf 1130533261996294212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957033582792) (lf 8707691956389057855526) (lf 131957033582792) (lf 131957033582792)) (lf 3162439)) (node (node (lf 59926403964941) (lf 1008923976489680950) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 882780298319101960) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 1108013064970485830) (lf 17114718383) (lf 17114718383)) (lf 3506559))) (node (node (node (lf 4765048839) (lf 123158724673571) (lf 4765048839) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 85221681004558) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 1044942875622146068) (lf 15101272217) (lf 15101272217)) (lf 114852565098911132447113276)) (node (node (lf 1204243) (lf 1135024763506229334) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 1130533259983028262) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 9076626836764408348708) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 3557138469) (lf 7527055302971760164908) (lf 3557138469) (lf 3557138469)) (node (lf 127008023060679) (lf 16846225488) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792233005) (lf 1153055656166457382) (lf 68726792233005) (lf 68726792233005)) (lf 3178841)) (node (node (lf 130303739076749) (lf 9298239987019668127816) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 1044943974328483848) (lf 130856783495310) (lf 130856783495310)) (node (lf 1153054011731837160) (lf 140753999036534) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 98966986489908)))) (node (node (node (node (lf 286739) (lf 918828892922937388) (lf 286739) (lf 286739)) (node (lf 131404458746023) (lf 747682759421771784) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443449541) (lf 1098955282677366796) (lf 16443449541) (lf 16443449541)) (lf 16443662517)) (node (node (lf 684626317392527492) (lf 139653010448510) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101717107859607) (lf 747682760361295894) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 1107967979624464406) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230)) (node (node (lf 5838921751) (lf 1080959578282000430) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 130852286480432) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 8707836070477622345764) (lf 15906676901) (lf 15906676901)) (lf 3506477)) (node (node (lf 8486322024707295297670) (lf 864791195690647598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 17181925608) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855504637150434525356) (lf 134155988795440) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211631))) (node (node (node (lf 1089541) (lf 918833290969448500) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 1107970729612066824) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1044925283033186318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310323415)) (node (node (lf 112709673787531) (lf 900814493138354220) (lf 112709673787531) (lf 112709673787531)) (node (lf 106115288719541) (lf 1130504672546062372) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 7305658340891777351716) (lf 778327) (lf 778327)) (lf 9482770506746634698944)) (node (node (lf 101715094462613) (lf 109964048924744) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 1071957876786708536) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 891803990382477350) (lf 16577847527) (lf 16577847527)) (lf 3359035)) (node (node (lf 3154485291) (lf 123158188687412) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 747672308155727880) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 140753059119160) (lf 140203907735783) (lf 140203907735783)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 112163273834572) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 137998105182220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 1153052356020912142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 206716105588792)) (node (node (lf 9731956875) (lf 15033958544) (lf 9731956875) (lf 9731956875)) (node (lf 2056381) (lf 91269867372582) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 1071946878650023972) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 172045) (lf 1135019266484961356) (lf 172045) (lf 172045)) (node (lf 15369609413) (lf 140754334285892) (lf 15369609413) (lf 15369609413)) (node (lf 15906726059) (lf 1044943976341749798) (lf 15906726059) (lf 15906726059)) (lf 3293511)) (node (node (lf 59927477723173) (lf 123158725656648) (lf 59927477723173) (lf 59927477723173)) (node (lf 990904631520952460) (lf 127552476020744) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 129757942218832) (lf 62129856946225) (lf 62129856946225)) (lf 95668451541038))) (node (node (node (lf 13355786375) (lf 1135017065582231619) (lf 13355786375) (lf 13355786375)) (node (lf 9002857884217955877012) (lf 1062934733740933134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 738672805482364950) (lf 778333) (lf 778333)) (lf 9445872513900345131228)) (node (node (lf 14161207443) (lf 139653010292862) (lf 14161207443) (lf 14161207443)) (node (lf 499757) (lf 1130537658029604902) (lf 499757) (lf 499757)) (node (lf 1990851) (lf 7969876235535350530084) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 125906229436549) (lf 7527091331768779194412) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 138004682096720) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 127555697311792) (lf 132507057873069) (lf 132507057873069)) (lf 3359067)) (node (node (lf 1062944631225090188) (lf 1080987069562355788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 184723389907016) (lf 1062977064535949320) (lf 184723389907016) (lf 184723389907016)) (node (lf 140753663525096) (lf 1153056760912593012) (lf 140753663525096) (lf 140753663525096)) (lf 13087801496)))) (node (node (node (node (lf 1204357) (lf 1135001675037114412) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 1130504670667014152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990910679371776148) (lf 1062977064804384780) (lf 990910679371776148) (lf 990910679371776148)) (lf 16443547829)) (node (node (lf 900803498022609030) (lf 1144052854756982908) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 135801968320663) (lf 127553751924758) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1107967979624726550) (lf 1810525) (lf 1810525)) (lf 141304359002337)) (node (node (lf 100615582834823) (lf 918833290231250996) (lf 100615582834823) (lf 100615582834823)) (node (lf 17114325175) (lf 135248185573424) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041038983332) (lf 1071984265669754916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457327)) (node (node (lf 3825606695) (lf 1008916279371300910) (lf 3825606695) (lf 3825606695)) (node (lf 128106595131529) (lf 1108016360619688046) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1108015258624950320) (lf 1957999) (lf 1957999)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 1080962877555081268) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 738675560435449868) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 9076536752677232869390) (lf 119311441748167) (lf 119311441748167)) (lf 1144050111280365782)) (node (node (lf 112711552868493) (lf 1080958478233501740) (lf 112711552868493) (lf 112711552868493)) (node (lf 105565532897460) (lf 90170356006948) (lf 105565532897460) (lf 105565532897460)) (node (lf 17114603743) (lf 8707610890496253411364) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 101715094446217) (lf 131954281480304) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 1130512371275055172) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1062940778772693030) (lf 16577781927) (lf 16577781927)) (lf 3522875)) (node (node (lf 11611234443) (lf 1008923976355463220) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 747672310303211528) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 1153055657374416952) (lf 140203907735727) (lf 140203907735727)) (lf 3473789))) (node (node (node (lf 1543577607) (lf 15033958467) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 1062934733606715404) (lf 101716973740197) (lf 101716973740197)) (node (lf 189121973370952) (lf 1044925283435839508) (lf 189121973370952) (lf 189121973370952)) (lf 2072827)) (node (node (lf 783705509597364358) (lf 1080973871396290632) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056383) (lf 882796796832153638) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 7231952429390097743908) (lf 1892581) (lf 1892581)) (lf 3211535)) (node (node (lf 1288081174635397134) (lf 1135024764043100246) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12027736550504451858498) (lf 138004280164422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68727060930667) (lf 1044953871946547238) (lf 68727060930667) (lf 68727060930667)) (lf 3178833)) (node (node (lf 90673421184014633310388236) (lf 138553499058300) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624729743) (lf 1107960283043069960) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662171696) (lf 1099005866923688024) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 109960827043875))) (node (node (node (lf 11208417415) (lf 123158994116684) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508519) (lf 747682760227078164) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696389844770111562) (lf 738672807629848598) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 9335178535360133824700)) (node (node (lf 3556941829) (lf 900814493675225132) (lf 3556941829) (lf 3556941829)) (node (lf 12953559213) (lf 138001057775664) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 1044943976207532068) (lf 7852630117) (lf 7852630117)) (lf 3227943)) (node (node (lf 1026919682161262724) (lf 7896107278036934131756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 17181925456) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104396091621) (lf 1107986671322202160) (lf 139104396091621) (lf 139104396091621)) (lf 3318163)) (node (node (lf 61026184060971) (lf 1135030265761988694) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728595) (lf 9076897037348888281096) (lf 1728595) (lf 1728595)) (lf 16443662515) (lf 15033720984)))) (node (node (node (node (lf 1204359) (lf 105564794544174) (lf 1204359) (lf 1204359)) (node (lf 62125695688749) (lf 85221278613512) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098999269854576788) (lf 6051207674188580175886) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 8523800663)) (node (node (lf 9597722763) (lf 12886147216) (lf 9597722763) (lf 9597722763)) (node (lf 9076626847213796245654) (lf 140754333909014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843421) (lf 1108013061749260310) (lf 1843421) (lf 1843421)) (lf 141304358772929)) (node (node (lf 118209782145159) (lf 1135006072345428020) (lf 118209782145159) (lf 118209782145159)) (node (lf 141300197728441) (lf 882806692436803640) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 9003074047650059616292) (lf 7449927719) (lf 7449927719)) (lf 3424565)) (node (node (lf 3288637449) (lf 8855355985369596788782) (lf 3288637449) (lf 3288637449)) (node (lf 1044945627757707400) (lf 6789140484234552836104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574767) (lf 140753863868464) (lf 69826572574767) (lf 69826572574767)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 963870386754863158) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579237) (lf 85221546786828) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 140747018207246) (lf 135804116164807) (lf 135804116164807)) (lf 1144050110474928310)) (node (node (lf 7527046280383705464964) (lf 900818891184865332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499755) (lf 1130533259848810532) (lf 499755) (lf 499755)) (node (lf 141302345490649) (lf 1153012775078117412) (lf 141302345490649) (lf 141302345490649)) (lf 3326211)) (node (node (lf 828746454143238280) (lf 963880281621315656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11953940561512800755778) (lf 1130522266879852612) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1080992019110461640) (lf 140748628820006) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195205)) (node (node (lf 1417261) (lf 123158188703798) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 9002758780282980319240) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 140753059217476) (lf 16040943791) (lf 16040943791)) (lf 3383707))) (node (node (node (lf 2617368583) (lf 139650862964862) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 140747891376140) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 9002758786880050085908) (lf 123709622509769) (lf 123709622509769)) (lf 2072701)) (node (node (lf 79724123619464) (lf 123158993698892) (lf 79724123619464) (lf 79724123619464)) (node (lf 1400987) (lf 137999850012710) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 1044936279626022948) (lf 1876131) (lf 1876131)) (lf 3227927)) (node (node (lf 1368227) (lf 139653010358398) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 1130538759688732742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930637) (lf 9076861025044543668262) (lf 68727060930637) (lf 68727060930637)) (lf 3293523)) (node (node (lf 95119232770189) (lf 1008923977697640520) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783528134) (lf 828737103596027912) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192107241) (lf 1108015266275442796) (lf 132507192107241) (lf 132507192107241)) (lf 131952335257712))) (node (node (node (lf 1188989884648439812) (lf 131956428636195) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93694038668630720082395158) (lf 891797948303196180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 8781388851895389683734) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102)) (node (node (lf 12147925139) (lf 1080958478770372652) (lf 12147925139) (lf 12147925139)) (node (lf 16980091053) (lf 138001997414448) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 972867685371740196) (lf 7852564517) (lf 7852564517)) (lf 3375401)) (node (node (lf 3691307015) (lf 1008918478260371500) (lf 3691307015) (lf 3691307015)) (node (lf 44535120437257) (lf 1108004265991782488) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091565) (lf 127556636950576) (lf 139104396091565) (lf 139104396091565)) (lf 3260771)) (node (node (lf 61026049810447) (lf 1144052858850623612) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728659) (lf 6789140486433576091660) (lf 1728659) (lf 1728659)) (lf 2007157) (lf 138549405089916))))) (node (node (node (node (node (lf 90117) (lf 810742501865848876) (lf 90117) (lf 90117)) (node (lf 91277957943849737030778894) (lf 698140414741495816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449555) (lf 747674509326467084) (lf 16443449555) (lf 16443449555)) (lf 7852564533)) (node (node (lf 110510650499205) (lf 138553498820732) (lf 110510650499205) (lf 110510650499205)) (node (lf 101717107957927) (lf 1071941933398343700) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 9076545764274534137878) (lf 1826971) (lf 1826971)) (lf 141304358887615)) (node (node (lf 810731505810817156) (lf 900815593186852910) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516143) (lf 16846225456) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 1107975676206120996) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 1035927981531652258) (lf 1135030262943416364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147973) (lf 138004683096174) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127393965) (lf 140751984590896) (lf 139104127393965) (lf 139104127393965)) (lf 3244397))) (node (node (node (lf 1335443) (lf 1144009973803499566) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 1062934733338279944) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 7305649321597894688782) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421719)) (node (node (lf 5167751181) (lf 131951597060208) (lf 5167751181) (lf 5167751181)) (node (lf 3825655861) (lf 137999715532836) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 747687701318516772) (lf 16980353229) (lf 16980353229)) (lf 1157564759124345056)) (node (node (lf 963870386017198214) (lf 123157517369398) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 140750441922744) (lf 138004280049720) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577798375) (lf 1153056755543883812) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 1333096279248781320) (lf 7527091336166825705524) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 13758980235) (lf 9002749773083725561864) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735787) (lf 1044953873154506808) (lf 140203907735787) (lf 140203907735787)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 1144014371850010678) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 1130511268005314572) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 1062977064938602510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 206716105818200)) (node (node (lf 3154239495) (lf 123157517303862) (lf 3154239495) (lf 3154239495)) (node (lf 1548467) (lf 1130538757407031332) (lf 1548467) (lf 1548467)) (node (lf 140752589668572) (lf 972867685371478052) (lf 140752589668572) (lf 140752589668572)) (lf 3211529)) (node (node (lf 972878684850651272) (lf 963882480644571212) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 13758963909) (lf 1071964473856475204) (lf 13758963909) (lf 13758963909)) (node (lf 131957033566408) (lf 9076626837863919976486) (lf 131957033566408) (lf 131957033566408)) (lf 3211591)) (node (node (lf 26941055082509) (lf 1080987068085960758) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 891787497708060680) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372026984762366017710) (lf 140753059233862) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539327))) (node (node (node (lf 9597689991) (lf 123158725419080) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759972) (lf 828747553117241358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564270233) (lf 9003074038853966594068) (lf 14564270233) (lf 14564270233)) (lf 141304224719085)) (node (node (lf 1543675923) (lf 1144031962760986710) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 1071947981182058534) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 1153022670682914852) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 88255274414894044026257412) (lf 1008901985585709100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909063) (lf 129752774836304) (lf 15503909063) (lf 15503909063)) (node (lf 110016382146554406048989228) (lf 1153056755678101542) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211609)) (node (node (lf 130304812884109) (lf 9372026963314640552008) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770662473870) (lf 127552476282888) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507124990184) (lf 9076870070726705397868) (lf 132507124990184) (lf 132507124990184)) (lf 100066498117686)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841537910636588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 85221278351368) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564237461) (lf 9076626823570268815372) (lf 14564237461) (lf 14564237461)) (lf 16980549861)) (node (node (lf 7379382255801213173892) (lf 139653010145347) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 135802102669479) (lf 85222217875478) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 140747555078166) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318)) (node (node (lf 10256777044238822162438) (lf 1135002773810544686) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575599) (lf 138004682096688) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 9076770951952484466724) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 3288653861) (lf 1008906383766503470) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147913) (lf 1071986464089030764) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368015970476) (lf 135255500439600) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244399))) (node (node (node (lf 872488965) (lf 123157383241780) (lf 872488965) (lf 872488965)) (node (lf 12148170899) (lf 140747891343368) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 8707601871202370748430) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140204310323383)) (node (node (lf 112711552835723) (lf 918828891647868972) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107974297) (lf 882795697320525860) (lf 101717107974297) (lf 101717107974297)) (node (lf 1040479) (lf 747687703466000420) (lf 1040479) (lf 1040479)) (lf 1157564758318907584)) (node (node (lf 101715094462601) (lf 112163072180300) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 140749837656120) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 91264834207782) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 3020251147) (lf 1008916279773954100) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162635) (lf 6789149491433807593480) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194343) (lf 9076861034940148318264) (lf 16175194343) (lf 16175194343)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 117660630409302) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 972862741059141644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 6051207677487115059220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206715971371064)) (node (node (lf 96216999387271) (lf 131954281414768) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 91267719888934) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 1098968476816900132) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 1279072875734794252) (lf 1144026465739718732) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 13758931077) (lf 138001997496390) (lf 13758931077) (lf 13758931077)) (node (lf 16040943819) (lf 127554489548838) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 59926403915789) (lf 123158994092108) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 1062924286098276360) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856716849) (lf 130857453862992) (lf 62129856716849) (lf 62129856716849)) (lf 98966986424372))) (node (node (node (lf 10134610055) (lf 963882476215304259) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424645268) (lf 1098963530759962638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 6789140491931134230550) (lf 761939) (lf 761939)) (lf 9445872513900345131196)) (node (node (lf 7748434236364146507923) (lf 1135039057157390448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 1130538757541249062) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 1044942876695887908) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 810742502000967812) (lf 1008906383632285740) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 138005084799056) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 1062950674377408560) (lf 139104127639757) (lf 139104127639757)) (lf 3391835)) (node (node (lf 1062952877763674252) (lf 1135030265090900044) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271052884082760) (lf 140753058725896) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 7986913395) (lf 112163273506892)))) (node (node (node (node (lf 1335429) (lf 1144008874291871788) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 882790748243132424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269854691476) (lf 9076861010750892507148) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1135041812513980596)) (node (node (lf 900803498022609028) (lf 94568201715756) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7010591510958326464662) (lf 138004279771158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 1044953870872805398) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 118207768879239) (lf 963869286505037876) (lf 118207768879239) (lf 118207768879239)) (node (lf 17114325167) (lf 138005219033136) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 1099005863434027044) (lf 1892455) (lf 1892455)) (lf 3309873)) (node (node (lf 3288653833) (lf 8855337970971087274030) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906121) (lf 140753998405750) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574827) (lf 140753326932016) (lf 69826572574827) (lf 69826572574827)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 1135006073083625524) (lf 4630618117) (lf 4630618117)) (node (lf 16308920467) (lf 1130493675819008012) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881991) (lf 1153011674090078222) (lf 122610110881991) (lf 122610110881991)) (lf 1144050111280365750)) (node (node (lf 112711552835717) (lf 963865987433283630) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717040857240) (lf 127554355945508) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827031) (lf 8781397866791225835556) (lf 1827031) (lf 1827031)) (lf 3195139)) (node (node (lf 119307280490633) (lf 138551351246972) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 107762542051396) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1071947978161651750) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 15772000427) (lf 1080987067951743028) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 7969741112153366380552) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 1044943978355015748) (lf 16175194287) (lf 16175194287)) (lf 3506557))) (node (node (node (lf 2617319431) (lf 15033983168) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025331) (lf 1130533258238197772) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272279) (lf 8707601874500905631764) (lf 15101272279) (lf 15101272279)) (lf 2089211)) (node (node (lf 79724190736521) (lf 1135017066924834888) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466539) (lf 1130511269750145062) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 7305739405685070168100) (lf 1925349) (lf 1925349)) (lf 3244303)) (node (node (lf 303139) (lf 1144031963297857622) (lf 303139) (lf 303139)) (node (lf 12027664485213765386246) (lf 1130533262130511942) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129722712141) (lf 1071984265803972646) (lf 62129722712141) (lf 62129722712141)) (lf 3211601)) (node (node (lf 90673421238059478307651596) (lf 139653010686078) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 140746615554056) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488510795824) (lf 1108013066178445400) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 112163273441356))) (node (node (node (lf 13355901063) (lf 1080976073842098252) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508503) (lf 85222083657748) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 7969732112650693017622) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 1243022085866012676) (lf 918828892184739884) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16980123837) (lf 107762541953072) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 9002902910864219226148) (lf 7315693637) (lf 7315693637)) (lf 3260711)) (node (node (lf 8412526040113556504708) (lf 1008916279237083180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 127557845606488) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057823949) (lf 140749836845104) (lf 132507057823949) (lf 132507057823949)) (lf 3514795)) (node (node (lf 26941189316623) (lf 1144037465016746070) (lf 26941189316623) (lf 26941189316623)) (node (lf 12470512451469747699730) (lf 1153056753664835592) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16577880275) (lf 15033630787)))) (node (node (node (node (lf 1335431) (lf 123156980588590) (lf 1335431) (lf 1335431)) (node (lf 7583703087) (lf 137997836746760) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 6125057700878335901710) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 11476770955) (lf 109961364504648) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 747687708499165220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 140753058840598) (lf 15101305037) (lf 15101305037)) (lf 141304224686305)) (node (node (lf 819738705199775878) (lf 1144013271600185396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115624304824) (lf 1130512370469748792) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 9076861023945032040484) (lf 7986798663) (lf 7986798663)) (lf 3473717)) (node (node (lf 3825508361) (lf 1008923975952810030) (lf 3825508361) (lf 3825508361)) (node (lf 1044953874296258696) (lf 738665111048454152) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826438324271) (lf 140753998102576) (lf 69826438324271) (lf 69826438324271)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 123157517459510) (lf 10000343173) (lf 10000343173)) (node (lf 31339638579221) (lf 137998104920076) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 1153022669206519822) (lf 135804653068487) (lf 135804653068487)) (lf 7986913369)) (node (node (lf 918828891648401546) (lf 963869285968166964) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 516147) (lf 1071946881670430756) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 828752495148138532) (lf 141302345474265) (lf 141302345474265)) (lf 3449251)) (node (node (lf 972861642219094152) (lf 123158725328968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953832472922519257092) (lf 127556503429188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957033582820) (lf 7231952430489609371686) (lf 131957033582820) (lf 131957033582820)) (lf 3227973)) (node (node (lf 26941055131685) (lf 1008916279908171830) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9076545756577952743432) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 9076861041537218084932) (lf 17114718439) (lf 17114718439)) (lf 3408255))) (node (node (node (lf 4764852231) (lf 918844280247222339) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025317) (lf 738675560569667598) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509721) (lf 127553281327124) (lf 123709622509721) (lf 123709622509721)) (lf 14020088513050675347516)) (node (node (lf 9731948684) (lf 1144026465202847820) (lf 9731948684) (lf 9731948684)) (node (lf 2056363) (lf 127554490163238) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 8707691955289546227748) (lf 1925351) (lf 1925351)) (lf 3277079)) (node (node (lf 1400995) (lf 1135039057694261360) (lf 1400995) (lf 1400995)) (node (lf 14430052551) (lf 140754334302278) (lf 14430052551) (lf 14430052551)) (node (lf 68727060930605) (lf 1153051258119880742) (lf 68727060930605) (lf 68727060930605)) (lf 3408215)) (node (node (lf 130303739125925) (lf 1080987069293920328) (lf 130303739125925) (lf 130303739125925)) (node (lf 122059348295822) (lf 1044936277746974728) (lf 122059348295822) (lf 122059348295822)) (node (lf 141303419363565) (lf 140753462165614) (lf 141303419363565) (lf 141303419363565)) (lf 138549405024380))) (node (node (node (lf 84122371432583) (lf 131956429054064) (lf 84122371432583) (lf 84122371432583)) (node (lf 93696104730989123407855654) (lf 85222083919892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 9002749780780306956310) (lf 1810587) (lf 1810587)) (lf 115457101795695841518534718)) (node (node (lf 99516071190661) (lf 1135001674298916908) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 10402529328) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 127554355331108) (lf 6778560549) (lf 6778560549)) (lf 3424553)) (node (node (lf 6912663591) (lf 8855355984270085161004) (lf 6912663591) (lf 6912663591)) (node (lf 48933166948361) (lf 140754334449752) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057627309) (lf 140750776483888) (lf 132507057627309) (lf 132507057627309)) (lf 3309923)) (node (node (lf 61026049777679) (lf 9372081028500401651824) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 738667310071709708) (lf 16309215443) (lf 16309215443)) (lf 8389566579) (lf 139648916717694))))) (node (node (node (node (node (lf 155653) (lf 819749701120606252) (lf 155653) (lf 155653)) (node (lf 96218744414351) (lf 738675560167014408) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443400389) (lf 1044926382410612748) (lf 16443400389) (lf 16443400389)) (lf 16980549875)) (node (node (lf 110511187370117) (lf 138553498501187) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015777091751) (lf 140754333892628) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 828744798566744086) (lf 1728715) (lf 1728715)) (lf 9445881521099734106334)) (node (node (lf 1237015) (lf 963865987970154542) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 129752774836272) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 140748494864420) (lf 16443613413) (lf 16443613413)) (lf 3440941)) (node (node (lf 1035923583015338118) (lf 1144037462198173740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 138005085749364) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167116) (lf 129757942218800) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309933))) (node (node (node (lf 1597587) (lf 819754099167117364) (lf 1597587) (lf 1597587)) (node (lf 7717953587) (lf 1130533257969762312) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215151174) (lf 738668409583337486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140204310421687)) (node (node (lf 9887797121270128132100) (lf 138548666826876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 466999) (lf 828752501791981604) (lf 466999) (lf 466999)) (node (lf 1826911) (lf 6789149506826970382372) (lf 1826911) (lf 1826911)) (lf 1157564759124345024)) (node (node (lf 963870385950048390) (lf 1080963976328511542) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140750441906360) (lf 1062950677531951160) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257863) (lf 828753594659766310) (lf 15638257863) (lf 15638257863)) (lf 3473719)) (node (node (lf 1333096279248764936) (lf 1008906384169156660) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 1925323) (lf 9076536749378697986056) (lf 1925323) (lf 1925323)) (node (lf 16175194347) (lf 1099005864776204344) (lf 16175194347) (lf 16175194347)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 109964048269379) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 891797947766325260) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 140753058775054) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 206716105818168)) (node (node (lf 1215997189164187654) (lf 1080963975791640630) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548459) (lf 140748495478820) (lf 1548459) (lf 1548459)) (node (lf 140752589668568) (lf 127554355068964) (lf 140752589668568) (lf 140752589668568)) (lf 3227913)) (node (node (lf 1269907) (lf 123158993764428) (lf 1269907) (lf 1269907)) (node (lf 112713432342661) (lf 1107993270875504708) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449976939) (lf 1153022670817132582) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 59926672416805) (lf 1135030263614505014) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 74772159791112) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974385) (lf 9076861042636729712710) (lf 1974385) (lf 1974385)) (lf 13087473808))) (node (node (node (lf 10134560903) (lf 123158724673603) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 127553751859214) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622395033) (lf 9076861015148939018260) (lf 123709622395033) (lf 123709622395033)) (lf 141304224719037)) (node (node (lf 3422740499) (lf 131956428898416) (lf 3422740499) (lf 3422740499)) (node (lf 499765) (lf 1130534359494672422) (lf 499765) (lf 499765)) (node (lf 1925315) (lf 7305793448880598712356) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 99517413499013) (lf 7527082324569524437036) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 138004547862608) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091627) (lf 882806686598234160) (lf 139104396091627) (lf 139104396091627)) (lf 3277145)) (node (node (lf 846771849111306380) (lf 9372081006510169096264) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 1062924286098538504) (lf 62127843418185) (lf 62127843418185)) (node (lf 140753663541484) (lf 9076897092324469669996) (lf 140753663541484) (lf 140753663541484)) (lf 12886237336)))) (node (node (node (node (lf 1106053) (lf 123156846370860) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 137997836484616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443449493) (lf 1044942875085275148) (lf 16443449493) (lf 16443449493)) (lf 139104664461493)) (node (node (lf 900799099506311300) (lf 139653010710654) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669463) (lf 828747553654112278) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 1044943975268007958) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 100615582834835) (lf 1144009973065302062) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114341567) (lf 134150821412912) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1153040262869221412) (lf 16443547813) (lf 16443547813)) (lf 3408175)) (node (node (lf 3825524773) (lf 123158188638254) (lf 3825524773) (lf 3825524773)) (node (lf 128107668906181) (lf 1108015261108060268) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298226494919463764140) (lf 17181769776) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 123157382455348) (lf 1409359877) (lf 1409359877)) (node (lf 16308936883) (lf 140754333794312) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 8781388847497343172622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204310192311)) (node (node (lf 95117487743109) (lf 963864887921655852) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115288719513) (lf 1130511269615927332) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321431) (lf 7969741127546529169444) (lf 15101321431) (lf 15101321431)) (lf 1157563658807279808)) (node (node (lf 119307280507017) (lf 117660630319190) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 140754334187576) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 972868784883105830) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 7181017131) (lf 8855337974269622157364) (lf 7181017131) (lf 7181017131)) (node (lf 59928551710733) (lf 7231871349203642138632) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192058031) (lf 1153051259327840312) (lf 132507192058031) (lf 132507192058031)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 117660629778499) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93091568007182266614972436) (lf 127553751842828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1777753) (lf 738671705970737172) (lf 1777753) (lf 1777753)) (lf 1024123)) (node (node (lf 9731956871) (lf 963880281084444744) (lf 9731956871) (lf 9731956871)) (node (lf 1564843) (lf 137999849750566) (lf 1564843) (lf 1564843)) (node (lf 843811) (lf 1107975676205858852) (lf 843811) (lf 843811)) (lf 3244301)) (node (node (lf 188431) (lf 123159664853078) (lf 188431) (lf 188431)) (node (lf 8412634141899923931268) (lf 1130522267014070342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 1071947978161913894) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539273)) (node (node (lf 90671650296583557193433100) (lf 123159665180758) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854107422429315212) (lf 1071931485487235080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722499121) (lf 135255500439632) (lf 62129722499121) (lf 62129722499121)) (lf 12886237328))) (node (node (node (lf 11208351879) (lf 123158993141795) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 140754333843470) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 7231862349700968775702) (lf 778323) (lf 778323)) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 1144046256412147824) (lf 1220629) (lf 1220629)) (node (lf 1024061) (lf 140754334040102) (lf 1024061) (lf 1024061)) (node (lf 8929278100447367282850) (lf 891802891542118436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 1026919682631049378) (lf 123158188621868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 138005219033168) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127639725) (lf 1071957873766367280) (lf 139104127639725) (lf 139104127639725)) (lf 3440987)) (node (node (lf 1062952877763625100) (lf 1144037464345657420) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184725470322764) (lf 8781713103371979554824) (lf 184725470322764) (lf 184725470322764)) (lf 16577896691) (lf 117657945423939)))) (node (node (node (node (lf 1597573) (lf 810743601377476654) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 1130511267736879112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098997070428668052) (lf 1153051256375050252) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2023543)) (node (node (lf 1138699) (lf 95667713343534) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 1107970730551590934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761933) (lf 9076770944255903072278) (lf 761933) (lf 761933)) (lf 141304358904033)) (node (node (lf 118209782161559) (lf 123157383151668) (lf 118209782161559) (lf 118209782161559)) (node (lf 1144019871287656622) (lf 17181138992) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7986864231) (lf 1108013062688784420) (lf 7986864231) (lf 7986864231)) (lf 3375413)) (node (node (lf 3825524745) (lf 9371846805035894243374) (lf 3825524745) (lf 3825524745)) (node (lf 1044953874296258756) (lf 140754334695542) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856929839) (lf 140753461166128) (lf 62129856929839) (lf 62129856929839)) (lf 3408241))) (node (node (node (lf 4630683653) (lf 1144013272338382900) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 747682759690207244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415303) (lf 1153012773601722382) (lf 135804250415303) (lf 135804250415303)) (lf 1144050111280234678)) (node (node (lf 774698310208405636) (lf 123156980432942) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105565532897432) (lf 138004279885860) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587351) (lf 9002758795676143108132) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 119309428007061) (lf 139650862874750) (lf 119309428007061) (lf 119309428007061)) (node (lf 1728707) (lf 138001863278660) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 1098969576328527910) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)) (node (node (lf 11745452171) (lf 1135030263480287284) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 1044926382142177288) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 127556502814788) (lf 17114718443) (lf 17114718443)) (lf 3539325))) (node (node (node (lf 4764803079) (lf 131954281570416) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447589) (lf 1071941932861472780) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 9002749779680795328532) (lf 14564384969) (lf 14564384969)) (lf 2056435)) (node (node (lf 79724123619464) (lf 1144024266179592264) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466523) (lf 1130512369261789222) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 828752496758816804) (lf 1990885) (lf 1990885)) (lf 3326223)) (node (node (lf 319523) (lf 131956428963952) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 1130534361642156102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129722712109) (lf 1108013062823002150) (lf 62129722712109) (lf 62129722712109)) (lf 3244369)) (node (node (lf 90673421238057828838834188) (lf 1008918480139419720) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040648847) (lf 7231952413996934955016) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792661942320) (lf 9076861052532334362712) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 15033565251))) (node (node (node (lf 13356032135) (lf 123159664312387) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258007) (lf 882790749048438804) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 1044925283570057238) (lf 1810643) (lf 1810643)) (lf 14093884496544902529086)) (node (node (lf 99516071190675) (lf 963864888458526764) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058221) (lf 138001863180336) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 9076689887159191650340) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 1368103) (lf 8855337969871575646252) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 138004280311896) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 127556502716464) (lf 132507057823917) (lf 132507057823917)) (lf 3162467)) (node (node (lf 61026184060967) (lf 1135039062526099568) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761491) (lf 6051171644292049518604) (lf 1761491) (lf 1761491)) (lf 16309182643) (lf 15033983128)))) (node (node (node (node (lf 1597575) (lf 123156979802158) (lf 1597575) (lf 1597575)) (node (lf 7583703085) (lf 972862740790706184) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254343) (lf 738668407435853838) (lf 65426915254343) (lf 65426915254343)) (lf 7986798679)) (node (node (lf 13624254603) (lf 112160387760204) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 1130494776941264932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 9076861016248450646038) (lf 16980386013) (lf 16980386013)) (lf 141304224686273)) (node (node (lf 963853893275631750) (lf 105565331324982) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1153027620231151800) (lf 101165472284728) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 1153051257985663012) (lf 7986798631) (lf 7986798631)) (lf 3506485)) (node (node (lf 3825606665) (lf 1080987067549089838) (lf 3825606665) (lf 3825606665)) (node (lf 1044953874296242312) (lf 7969732104954111623176) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826438291503) (lf 1044942878038065208) (lf 69826438291503) (lf 69826438291503)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 123157516673078) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 828747552983023628) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068439) (lf 1044943974731137038) (lf 135804653068439) (lf 135804653068439)) (lf 7986913337)) (node (node (lf 918828891447050372) (lf 123157383086132) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 1130534359360454692) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 882795691481890852) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3482023)) (node (node (lf 972878684850667668) (lf 1080973871933161544) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681079912863791333380) (lf 138004280148036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 828753596270444582) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509)) (node (node (lf 59926672416811) (lf 8855337975369133785142) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1153012773199069192) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 127556637032518) (lf 140203773452463) (lf 140203773452463)) (lf 3441023))) (node (node (node (lf 2617434119) (lf 918844288233209928) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 1130493675953225742) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441666201) (lf 1098959680723877908) (lf 119311441666201) (lf 119311441666201)) (lf 14020088513050675216444)) (node (node (lf 9731948680) (lf 123159664787542) (lf 9731948680) (lf 9731948680)) (node (lf 2056347) (lf 138004279902246) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 8781478931584518651940) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 1466531) (lf 1144046256949018736) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 138003205521488) (lf 15503794375) (lf 15503794375)) (node (lf 62129722466349) (lf 1153052357631524902) (lf 62129722466349) (lf 62129722466349)) (lf 3424599)) (node (node (lf 130303739125901) (lf 1135030264822464584) (lf 130303739125901) (lf 130303739125901)) (node (lf 130855441318030) (lf 8707691939896383438856) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419363561) (lf 1108019664321953908) (lf 141303419363561) (lf 141303419363561)) (lf 94568939978796))) (node (node (node (lf 110510650499207) (lf 131956428636227) (lf 110510650499207) (lf 110510650499207)) (node (lf 93696104730989123407855638) (lf 127553751908372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 9076536757075279380502) (lf 1827027) (lf 1827027)) (lf 141304358953199)) (node (node (lf 10268876933) (lf 1144008873553674284) (lf 10268876933) (lf 10268876933)) (node (lf 4228309039) (lf 16844980272) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1062939679261327396) (lf 15906709733) (lf 15906709733)) (lf 3457321)) (node (node (lf 88859811120685952352403462) (lf 9371864818334892130348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 129757942603884) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590605) (lf 15569911856) (lf 139104127590605) (lf 139104127590605)) (lf 3342691)) (node (node (lf 91276186993368266130636814) (lf 698134917183275016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 1044925282898968588) (lf 14430134419) (lf 14430134419)) (lf 7852679221) (lf 139648178307139))))) (node (node (node (node (node (lf 286731) (lf 105564660326444) (lf 286731) (lf 286731)) (node (lf 131403384971431) (lf 1130493675550572552) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832836805) (lf 127552744456204) (lf 14832836805) (lf 14832836805)) (lf 139104664576181)) (node (node (lf 110511187435657) (lf 138553499082876) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015777091735) (lf 1130493676490096662) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 127553415544854) (lf 2056403) (lf 2056403)) (lf 9445881521099734106302)) (node (node (lf 3691175955) (lf 123156980498478) (lf 3691175955) (lf 3691175955)) (node (lf 1040447) (lf 138004547862576) (lf 1040447) (lf 1040447)) (node (lf 15906676933) (lf 1044953871812329508) (lf 15906676933) (lf 15906676933)) (lf 3457325)) (node (node (lf 1035927981061849222) (lf 1008905284254859310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 138005219967094) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298240007368016167084) (lf 130857453862960) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162479))) (node (node (node (lf 7158066364012550996100) (lf 105565197197364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7717969971) (lf 1071941932593037320) (lf 7717969971) (lf 7717969971)) (node (lf 103366625961301253300994070) (lf 7969732108252646506510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 135805995245751)) (node (node (lf 95117487743115) (lf 139648178454654) (lf 95117487743115) (lf 95117487743115)) (node (lf 466997) (lf 828752499644497956) (lf 466997) (lf 466997)) (node (lf 8523604055) (lf 7231871364596804927524) (lf 8523604055) (lf 8523604055)) (lf 1157564759124213952)) (node (node (lf 84122774184073) (lf 1144014371111813174) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 1130533261190987832) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 882796790993518630) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 1400875) (lf 900825490670551092) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1153011673687425032) (lf 1663115) (lf 1663115)) (node (lf 132507192090799) (lf 1108013064030961720) (lf 132507192090799) (lf 132507192090799)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 112163072270412) (lf 11074183301) (lf 11074183301)) (node (lf 93089501971846011145191444) (lf 85221547048972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 9076861011850404134926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1693418338862694456)) (node (node (lf 96216999387275) (lf 117660630253654) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548443) (lf 140754334023716) (lf 1548443) (lf 1548443)) (node (lf 140752589652184) (lf 1062939679261065252) (lf 140752589652184) (lf 140752589652184)) (lf 3326217)) (node (node (lf 1269899) (lf 1080976070956417100) (lf 1269899) (lf 1269899)) (node (lf 13490495621) (lf 140750642962500) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 1044942876830105638) (lf 16040960235) (lf 16040960235)) (lf 3260743)) (node (node (lf 59926672416781) (lf 1144037462869262390) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 972852292208689160) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 127557845057616) (lf 62129856946257) (lf 62129856946257)) (lf 94568939913260))) (node (node (node (lf 11208302727) (lf 123158725681224) (lf 11208302727) (lf 11208302727)) (node (lf 9002839869819446395028) (lf 138004279705614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 6125057705276382412822) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141304224653533)) (node (node (lf 10134659219) (lf 138553498665084) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 1098969578946330662) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 882795692287361060) (lf 1925283) (lf 1925283)) (lf 3440927)) (node (node (lf 125906229502117) (lf 1008905284120641580) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 130852286480464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057873101) (lf 101160438923312) (lf 132507057873101) (lf 132507057873101)) (lf 3342681)) (node (node (lf 1062952877763674276) (lf 1008923977966075980) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271052884082760) (lf 1044953869933281288) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140753663541480) (lf 1153056760375722092) (lf 140753663541480) (lf 140753663541480)) (lf 12886147139)))) (node (node (node (node (lf 1138821) (lf 123158389948460) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 828747552714588168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269854691524) (lf 1044953870201716748) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16980549813)) (node (node (lf 900803497552822404) (lf 1135039058432458864) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135801968418983) (lf 882790749182656534) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 127553415806998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304359002353)) (node (node (lf 118207768879251) (lf 105565197107252) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292335) (lf 138005084799024) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1062977066414997540) (lf 15369543845) (lf 15369543845)) (lf 3440943)) (node (node (lf 2617548809) (lf 7527172397661583638574) (lf 2617548809) (lf 2617548809)) (node (lf 119310502109321) (lf 1130538762238869612) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298240007367613317292) (lf 1099008059235991600) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309935))) (node (node (node (lf 2483101701) (lf 123158390014004) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 698140415009931276) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 9002749776382260445198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 135805189939383)) (node (node (lf 112709673787525) (lf 123156846215212) (lf 112709673787525) (lf 112709673787525)) (node (lf 106115288703129) (lf 891802896575283236) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 1044926384021225508) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 119309428007063) (lf 15033958552) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 891820488761327684) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 127554489286694) (lf 16577781959) (lf 16577781959)) (lf 3473723)) (node (node (lf 11745468587) (lf 1008918478797242420) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 7305658325498614562824) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734831) (lf 9076897063737167347768) (lf 17114734831) (lf 17114734831)) (lf 3441021))) (node (node (node (lf 1105927) (lf 15033958563) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593222676) (lf 138004279689228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401673) (lf 738671708118220820) (lf 5973401673) (lf 5973401673)) (lf 1040507)) (node (node (lf 11745239183) (lf 123158725263432) (lf 11745239183) (lf 11745239183)) (node (lf 1564827) (lf 828753601303609382) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 140748494602276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)) (node (node (lf 778255) (lf 1080981568514555990) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 127556637646918) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 140748629082150) (lf 1941613) (lf 1941613)) (lf 3457357)) (node (node (lf 90673421238059478307651620) (lf 131956429291632) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 1098953083654111240) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662171728) (lf 1108015258624950352) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 13087801488))) (node (node (node (lf 13355835527) (lf 123158993141827) (lf 13355835527) (lf 13355835527)) (node (lf 31339772698647) (lf 738675560972320788) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007699) (lf 7305649325995941199894) (lf 1007699) (lf 1007699)) (lf 9445872513899808129212)) (node (node (lf 3556941843) (lf 105564660236332) (lf 3556941843) (lf 3556941843)) (node (lf 12953559221) (lf 101165472088112) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 7969885242734605287460) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 1026915284114751620) (lf 7527172396562072010796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 17181139024) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 1098979471933243440) (lf 130307900154029) (lf 130307900154029)) (lf 3490139)) (node (node (lf 1433647) (lf 1080987070233444438) (lf 1433647) (lf 1433647)) (node (lf 184725470322760) (lf 9076861008551869251592) (lf 184725470322760) (lf 184725470322760)) (lf 16443662547) (lf 15033630755)))) (node (node (node (node (lf 1138823) (lf 819750800632234030) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 1130512367248523272) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269451923604) (lf 6051198666989325418510) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8523800691)) (node (node (lf 1006739467) (lf 98966248226868) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 1130538756467507222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1024093) (lf 1062977065475473430) (lf 1024093) (lf 1024093)) (lf 141304358904001)) (node (node (lf 118209782145171) (lf 1080962876816883764) (lf 118209782145171) (lf 118209782145171)) (node (lf 141300197744825) (lf 17181925424) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927751) (lf 140753058955300) (lf 7449927751) (lf 7449927751)) (lf 3391797)) (node (node (lf 3825606693) (lf 1008918478394589230) (lf 3825606693) (lf 3825606693)) (node (lf 972888033719779464) (lf 738665108900970504) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856897071) (lf 1108019656671526960) (lf 62129856897071) (lf 62129856897071)) (lf 3441009))) (node (node (node (lf 4630814725) (lf 105565331415094) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 1130494775330652172) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 127552878673934) (lf 119311441649815) (lf 119311441649815)) (lf 1112522164304265398)) (node (node (lf 918813498284261508) (lf 1080959577745129518) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 499763) (lf 1062939682415673380) (lf 499763) (lf 499763)) (node (lf 2089183) (lf 9076545771971115532324) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 119309428007049) (lf 918844285347528776) (lf 119309428007049) (lf 119309428007049)) (node (lf 1613893) (lf 972885282054144068) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1107976775717486630) (lf 132506789388489) (lf 132506789388489)) (lf 3178821)) (node (node (lf 15772016811) (lf 1144037462735044660) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 8707610875103090622472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 1044953873959813188) (lf 140203773485231) (lf 140203773485231)) (lf 3359103))) (node (node (node (lf 1543626759) (lf 138551351337084) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447573) (lf 1107970729880502284) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 1044926382947483668) (lf 14564384921) (lf 14564384921)) (lf 2056427)) (node (node (lf 79724123619464) (lf 963882480107700300) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056371) (lf 91269867634726) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 7969822192339821985828) (lf 1876163) (lf 1876163)) (lf 3195157)) (node (node (lf 1351843) (lf 138553498730620) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 1130537660177088582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722662989) (lf 140753058971686) (lf 62129722662989) (lf 62129722662989)) (lf 3277139)) (node (node (lf 90673421238059478307602444) (lf 8855355999663247949896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845455) (lf 7305739390291907379208) (lf 16040845455) (lf 16040845455)) (node (lf 1657386792527724592) (lf 1071986469256413292) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 15033983120))) (node (node (node (lf 1122313) (lf 123159665205334) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 1130511268542185492) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 8707601875600417259542) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014)) (node (node (lf 10268876947) (lf 123156846280748) (lf 10268876947) (lf 10268876947)) (node (lf 16980091061) (lf 108862053597232) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 1153030367264423972) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 3691372583) (lf 7896125292435443646508) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852101) (lf 1130533263338471512) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104396091597) (lf 140750642249776) (lf 139104396091597) (lf 139104396091597)) (lf 3195235)) (node (node (lf 61026184060943) (lf 1144046261780856944) (lf 61026184060943) (lf 61026184060943)) (node (lf 1990867) (lf 6051207673089068548108) (lf 1990867) (lf 1990867)) (lf 9224480056519836713138) (lf 131952335323248)))) (node (node (node (node (lf 1204363) (lf 123158389964846) (lf 1204363) (lf 1204363)) (node (lf 1369155862660497452) (lf 127553751810056) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48934106488855) (lf 6789140487533087719438) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 117657945899094) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 90170355744804) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 1153052356557783062) (lf 1810637) (lf 1810637)) (lf 141304224555201)) (node (node (lf 963870386017198226) (lf 900819991233364022) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1153027620231151800) (lf 138001057972280) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 9076897052742051069988) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 1333096279248781348) (lf 1135030263077634094) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1679563) (lf 1044925282630533128) (lf 1679563) (lf 1679563)) (node (lf 13503521126143666995246) (lf 127555697508408) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 123158390030390) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412501) (lf 828739305504964620) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 127552878936078) (lf 135804116066455) (lf 135804116066455)) (lf 7986683961)) (node (node (lf 918828891648401540) (lf 900819990696493110) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11585104751533025017898) (lf 1098968479434702884) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709958095064) (lf 891802890870849572) (lf 123709958095064) (lf 123709958095064)) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 1135017067461705800) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940559313576148996) (lf 1062957274601717828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108541542600) (lf 1044936279760240678) (lf 128108541542600) (lf 128108541542600)) (lf 3342661)) (node (node (lf 59926403964965) (lf 1008918478931460150) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629957) (lf 828737101985349640) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 1044953874094030918) (lf 16040911023) (lf 16040911023)) (lf 3473791))) (node (node (node (lf 4764917767) (lf 963880282359513160) (lf 4764917767) (lf 4764917767)) (node (lf 134702322458773) (lf 747682759824424974) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 8707691946493453205524) (lf 15101272265) (lf 15101272265)) (lf 14020088513050138345532)) (node (node (lf 9731932296) (lf 1080981567977685078) (lf 9731932296) (lf 9731932296)) (node (lf 9224227824150015983770) (lf 1062940781927301158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 9002839860469435924516) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 1351717) (lf 1144052854018785404) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 15570526288) (lf 13490512007) (lf 13490512007)) (node (lf 68726792429645) (lf 9076897053841562697766) (lf 68726792429645) (lf 68726792429645)) (lf 3490135)) (node (node (lf 130304812884133) (lf 1144037464077221960) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528078) (lf 9076626821371245559816) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419347177) (lf 140753864818804) (lf 141303419347177) (lf 141303419347177)) (lf 95668451606574))) (node (node (node (lf 110511187370119) (lf 131956429316208) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104703966975552176150) (lf 138004279754772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 1153011674626949142) (lf 1827019) (lf 1827019)) (lf 141304358953183)) (node (node (lf 12147957909) (lf 810743600639279150) (lf 12147957909) (lf 12147957909)) (node (lf 516151) (lf 118757658394672) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1071946878650286116) (lf 16443580645) (lf 16443580645)) (lf 3522857)) (node (node (lf 100617059360903) (lf 1008923975818592300) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039095304) (lf 138004548878444) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104127590573) (lf 17180524592) (lf 139104127590573) (lf 139104127590573)) (lf 3178861)) (node (node (lf 91277957943850287122169894) (lf 698136016694919176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 9002749775282748817420) (lf 16309182611) (lf 16309182611)) (lf 8389566565) (lf 783720904101576748))))))
set_option maxRecDepth 524288 in
private def p27676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111c23e84489db7115c7344ed9819e309276bc5ed0a1613b2769ced11da6042a76ac0c901b53b4e76387469da3146c21183569d9f04b4032808e853714bc034836685330a64165829a817300e406980b89d9b0fd420a4ecb89fe14fa369c79d0da53b2621b83669d8f1e3436d426b87260242133c26b0586099a762c499095a12fa714c0751c5138de25784c2824712dc2d78684823f0c4c71b40198246006408f4ec382ae010c0b5458f873e0f6a2c5c49908be12fa269c58f09a6162a760c7b10e0f1e6c3834ebf8a1e05ca75ec5ed0c253aee24c84be9d730c3c1494eb789d6009a75ac0e702393ace2688eb189a6170a6fcc48107b50806100864f1bf13abe04c80d09d5b12cc24740b9813202e231cc6530ca21a9a31ac63509ba18e2755c30b1ce93aa6239847707b1131e24c8e80898b131c23984c48f871f0c398c2bf0e6a1cc2753c27d1d4b1ef4391c7a30e453a8e294867d0c653a862d786a69d3f026405b4e9d828e02da74dc15b0362009a74cc30b06353a5e06680dc8d631ac43a083549d2b0fdc2fb4e938a3e0d5619483549d230ca403083569d1f08a416f4e878c7a18ec6d146f582b214b427646b78dea1adc3a483589d0b0e4429c4e838a5a019c0c24e4f811e02443d0c06301b51bae37586bb8f4e1b0a340c1e30ea1196e3a087a50d8117be0d7820c88070bc472743bf80c60f6a1dcc4ed0caa17cc24740ab8a0a176c331858501560efc2c383b908061a943408409097d100e34c84091d050ee61e186630a0a176c35686a3061a0bc432983b905b20c6c0f2840302ae012c0b8440d8a4214ea201c2f104b60792055c5050bb6198c2c280ab1d090f1635d87a0877b086c0bb8d2e86a30c9c19e425386520d420f1c7a50e81077623d848d079102ce326865a8157094c34086530bde14142ed86630b0a161c05880b303c20ef405583c503ba078c2068403091d10363408145081a137427484eb004e14ec7434e8d80c63a2603483da9d0f1a0c73fcb01112b2acc0c58ada8d0701b4745440d85aa184c20682610d06118415786ac8d070b54341867d1cfe0aa4356845308be225414e81590a5a13b400e85c1030922562a0814505120474035820d112939fe2dd8e7e912b2c0456d8a6503e6225273fce870a763a24276801b011239fc1cc85c107aa2c0456d8a6503e61f22744c01d066202241cc8e7e84a717bc2ed85050cc6161c2c286a30976094c24683c9016211847444e8b80ea0f6a744c45f1cfd3a1e0ac852d09da00740c34e7f8a82024459d8b5f1d0e287a129c6630bb61a8c25d84b90d4a391c178850501620ef40ee8e7f0c26100c24782d104a60c6a73fc6551cfd094e1298e1105be117c048854116c2288459e8e8786f2226a2f7c5db0a0a198c2c285ef0d46126c74145ef8a0a176c33185850b0e1a0434185ef028a0b1c23d8489091a12fc1e486ad0166078418d8e870c2613742088103026214ec5808ab30332287a743c2c70636122423d825d082117be34186810ca6176c28286630b0e161474383bd078a07740f184bf091e0b7c35685ef0636094c3094e878a0a176c33185851d0b127c72243b98cc6176c1dc83bf08123a0c3408405091d3a0e3518e81895e12fa73fc5ef091d02fe307866c817702ec00780be9cfb127c1a183c89cf7194c25a862d0d1139e6305860509d939de17585610cbd19be329830d09621a64344852905e612743378547064939ce2588e729ceb06bc1094e738ca61a64738c30d0d151ad6251866e864b1944336866f0bda1414276432382ae00f4286825b02e1024e19282c106450246049800d01211ace00586b50d65398e21f8e629cdf36046b4863f1b1539b6189868c9cd7056414481869cd30fd42224e67886a0d9a732c1590a4e0612731c2911c91398627f853a9cbf17b414686369cbb08c416f4e5b893e0f2a72cc2290529395e39c833e9cab039c090468d8ca61a32729c32f02ae012c0134e51893e123a727c1af03c91b5e3d386d68f0f1e943c34e4d8a1e012c1a64e4b8ee21cf2724c5ed0c6d027e0a3809e8ecb1e343b24e47893639161cf83c89c8716441094e418a62061a0c4c159031138fe073811a9c7b03dc07e80269c77138c3094e39893e104271bc653096e17043454e3582b214cc0c44e3387ea105a718c73b0f3a1b32717c2f306411e0e3ce87829c5b19443374e2b8f4e1ce2714c533030d1c0e3d687028ebf1dcc3af4e278d761d72712c4a30799388e1788e0c8d0f194c3434e218c020b9c32e4e1f82c233123c9c5470b0d174e3c985d29c3b1c643d187ae8f6f1edc3dc87149c3706bc107454389a218ca2a0c54109a2150a3ccc6bf0f651e4e3db87b90f251af635e87989c0b0ba47024e199be21ea270bc7bb1c2b1eac7054e1385e20c6a705c2e51c1538461578dee9c1f056c0ae82de9c1b06bc0f54dfd8c9a37f2705c64d092e180432e46dd8f5a1b7238bc7ad0e2d38261998335091d381e2ad81d29c0b125c2ad865e9c0708a4700c1af05ea0b7a6ffc22304f937f624b865c9bf703fc0a146ed8f4a1bb23bac6b10eea133a6fcc6791bef1efc388c79b0e211c2e3dc870a9beb039c0134df387ea104a3d5c7ad0f551b8e3dc86e28dd31dcc3744df18f721eda6f7c2ef06351b7e17a81e68d7f1afc36f43a187420f1a6f6c54d05b2123a6f5c3a507b1) (q (ReplayFast.packedGroup 6 0x1e3a147ccc119f6149c0ac8cd5000a0da46828f210a7e06140c38ecb19ce13f4102828f1a0233f4558803b0072313c1338bfb03d209141da81c712ca0f3e24f83ce9563135c00283691562023404780c70266009c1fc80ea9a0b33540ce8b9a800b00147738d049d9b0c3434b83209a0b34140024e558bda18c2682cd0519563c6c5cd4d0580e201b4777491389fa151c2ec85888d9b13241aa435386520d4a20cccab19aa06545cd40e59d961062002c005173633ec36680e491eb056471447919a063b2c3c846cd8a4a0e2c47a8ecb0fa2150429f8ce70b8a13bc27e832719fa244c047802900722fec1da833f0e7a1cec3b8879d0f0a1b3468281c7198134162b180a50a8a025c7874913826e04c420a48f599aa14941c5853f09fe340420c87418c8233e220ccd0119aa399c7924415882a11d420c4739843a24b470988f4843f0bc40f240e599f600145cd821f19da3bb41c9839119f2339c39c80e502560224008803b00722fec3a0889f1d9a0fd427f841108e6127c220889d0a460ed4782853a8e83106c20e8edf0241039667c8ced18e2039428f841f0652017c3a040e599da33e4638841f00be33ec0028b9b065232ac07281590a4e061c098826d0516313c68180e31da51ce667d8005173633b410f8eed0722339c1c98cf9010e3b944898cc11df232ac28f806117f600cc194873905663c9c12e8e551a020d5c7758edc8e7301841468ee91a0607d47788cff0e861e9c39c8edd1a02341478cc4ff1e1b1774206491399f600145cd8ced043e3bb41c88ce71dca2fec0198083010e0e4c67c832918e2017c20f80e50a3e0d5c3a187470f4e1e3439c86db1dba34040a48c4f04ba0acc136824d8216038408140e599da33e4638841f00be33ec002829f065232ac0ac8527030e09b41458d03088e3b443a381a10c761e3437e8d010db61e6c085871b01ca038c1268c4f04ba244a772cced043e3bb4043839119ce0e4c67c80d31982309402d8ee51956147c0f9814d18e23c347748f191c7e313a78cc05b065200d476e8d011e321d061ab87410f4a1d842284f198836107468185231c913ba628f815504da0a340be8d030dee3ba47784f0d984a016c78c4ee5984a149c7358ee49ddb3bb4786808c9ddb3bb4638812b011e3c3601d80391e4d3bb67768bfb1e1a023c01d8f27989e05245fd4f0d826205246274eed81a63bb210fccd5043e13bc7868393072233e467384f319fa18fc6828d030bbe3cb2786c53f0a4e1d2210fccd5043e31c47938f0d1e513cbe27f8f2d8a4614ea786c39319f205642938f0d030d3cae242847f08813c9e79481590a4e061c29f829109fe340c3c7c63d1a01087e10f874999563c9c66a471385a6083210fcced0e922fec0ac8527030a087c6768f2119ce0e4c67c8bfb00663bb4194805f083e082c67f851706ae1e3c3a1433d8a7613b40db85a70425087e7908ce70066149c0ac818503de0ca42a0853f0b8a13f467e83b5067a1cf43b887131982071c10f474999aa1d24794ccab1e4f06446604f178e721e9c0308f168e9333540ac8527030e3c9c1c98cf90e9231c4786c2911e191d266768f27072633e42938159030a07bc66a841f00be0ca43208d011a0a13fc29d85c50bbe177467e8cff0a2e15143a483569e4f149c0ac818700723354046853f01a613fc6128d01029a31c41488f258c7a340a791c30905260b0c18d4ef39de633fa790c5271e070e447814f1f851a048278ec48508810f06197804507813c561cf83de9e2715142b14ec98a4a0cc41c38ec88787137c270802687830f0c1a643bb87820eec24744398872123a733c3310a460e1c73340078a2e0d52002ccfb000e001478e46d5893a3a02002c4ef02b2149c0c3853b0a7e09b436a8d031e2633547358c71000a339c2798f059e0a33f2002c38d070633e40028cec8dab149c36a4f07822a050277dc0551de1001e0038cfa800b146c0024007800e3c1c76cc5271e39395e3d38777099d001e0038f1c8f2318ec68040079e2a001c72b87d119ce33e42928f0d19aa39ac3c88c709caf1f4467380311cae32ac02986bb1df5395e29286d582b21b540c347d18a4a0e0c781479180a20c9c01880790d861e3e3d38e568dab0a2c36a46bb8d7601e236acf1319a9001e78a8525066233f41c383670a7e15047658437086a13642808d0118e2340c67385eb00a20c9c00381851e39001e2e281ef0b6633fc2a285150b3e1e243c887a70e661ddc36a84cf000e1f440628ed88e931d242cf87710f1d3c566768f1319aa3c5478eccab1e37064c660400580aa0ca420f800506ad3c6639c87a71e2f1d0c7494f1580aa0ca40ac85271cd6061c638826d0516340c7688423000b1d043a387a50f1a1b0436d8079000a042a789c19d19813c4627e853a9e1f33fc1ea8c249e0f13f47834f0d8c7e340a785c28b030d395620d841f18e204a472a4f098bbe14ea783c53b1e0b177c6824f038a0214fa77dc3271df53c0606780dc9dff06dc16f46bb8d761ce277ec0311db93bee018833e8ccb19943094ef98a4e39aa77bc159030d3bd629381590522061a779c5dd1a093bc6194851b083a0d5a777cc711ddb05346124eeb9c561d0a774c7330e953b9e0318c2500ca3b960a68c709dc711fc1e34ee189c6170a76fc28d1a053b7619384f7067d11263208d00888f) (ReplayFast.packedGroup 6 0x49c06d8ded02b21d743c883dd0efa14b40c28ef703de16cc0868e050f4e39346138cef1a16016c28d83550e8a1b4c0628095004e135c29e8d069c9b276443389db004e029c4b9821d197e390620e8ccc9c0b2594197802701520e9c1a683db0a1611f42094ded800a37b41ee877d1c0a0a7c3dc89c9012638862ee85409c0f34043a2875507de17142a04e059c0a32b40c88cc29c0b0dc465f8191195137b63c687b899cb3a042578c4e8f7333140c88cae8f5b14b40c247a78f4e33bc1b58ce88f4f0ddc1b88ce48f4b126471b47a3895e163a3cec26d00311e6e27e85388f2314cc1b3478d8a4a0d9a3bece81095e1e4239ec5290e7902ae2a380aa8ef7195c6f6477985d6381a3b9c5c91ddd1dc61978ed68edf0ca4768476b8c9a39da05fc651017d19be3378e728cc31934330416382a6058a19cc32706710cee193833a86830c9c1a0417d82aa05f21abc32906ad19d632786748cf7193c33d46778c9e19da3abc64d1c091cd63268e208cbb193432e435986520d6232fc64d0cbd19e632786788dc31cd437047338ee61d5a35cc7330d711b1e39986c687e71dc41f9474f8f361d3a37ec79b0df91c663d187188df71e8c37d472f8f5a1cba357c7ad0d5d11c63dc84708e3f1ee438f472d8f1a1cb23aac79d0ea91b2e3d386ca80171e9400544cf8efa133a3b4c77b099d1d663bc84ce88e31da423847578ede11c2397c76b08e10fce3ac83f28e5b1d5c1f942bf8e5a0afa395c72f057d1abe39582be80171abc00546b98d72002a71ac4e30b0d001e02d80069c53114c762426b826e09aa14dc3310535380e1ba8efa9bfb055c75f4d038caa3a52091c653024534060308e928d6b194435a4cff8616384a67ec6531ce133ee0388e6a81d7051407545f78caa17da342c6530d091a2632986888d17194c345418582b206120c1c159030505ce0ab817282e3055c0b8416d82ae05b20b7c15702dd06060ac81808a9b195c2a6466d8ca219b2335c6510cd519a6328866886cf0cc41b3423582ba08d20b5c15702d519c6328867099f30bb46fe434d865e0d323aec0710eb9039625b80e4834314bc0d04ced80e23be2673c3111cf5335603a8e3499830cbc7264cab85a60b3414a4c71804e137c0c241ed802204720f4c1e9058a07b2627c47707bd30962d985e297f7033c06d4b9b87120cc421a829a92cb11cc3c8c47707b50f0628383c08f1f0c3c701418780ce0564741852d040e08240c3478b80ce0a3a37bc7330ded061e0c3878985060b7a3c0c39f07951dde29486fe8edb00fc1c78ece8ebb05641488e408e9b12142254749851200623a0c159051614c40c1428f82b20a3a379c3290de51cf67708630867f0c9c19f46ff8cfa18c22cfc1590b3d1bce20f83568ddf05641488e288db3109435bc4710eba1e8c3b6459f851238a2147c5311e15042e30d894081cb1704736400981c6042a002ccc1000a0da4072800917360a3c0348cfb0876313c3e88ce7064e14942cf81370e7a3b94047459f99f600141b4828f0a4a03940048b9b00d210ec76587d1082910ee0988eea80133c6c0044439887610e221fc0731d910dfe1e9848e83430cc4039843f06cd00261478cfb0a4a00141b48cab00ea03940ac818705160d3c004829f03421bfc39a874d0f220dfa004c005051e01d467d852501ca39ac638805106d23b2c6808159030e0a2c68185eb04da06140f7833106ce106c3e885410a7e339c2e285b309de13f41938cff19fa14542a2859f0f121e2c3d3879d0eee1b640044449893e104a072c0e519f23354377844881cb33ec14780e500d21ada20cc3691d95039607284188ddf0a3c002836919f6149476540e5851e00141b48cfb0a4a01d466a853f09fe34043a08cfb000a0da4147852501c91ade66a8525000a0da473389648013133c004810a851f0a3c0278ced065233ec3778b9b00ca019c0318c71195630940aa851f0de614842918cff1a0607ec21182770d6d1bce66086ef173633ec0028ced06d214fc27e8cfd0a820a3c0318c2500ce32ac0328c71009e3bcc0f9851f02aa0ca4379878b0f3a1d143788359021205f2379c5450b92167a377ccfb1db23ba236dc7a70f011ade35b817c87c30e7c24743dd87ba11fc1f0428f99da0ca4002836919f60a3c3778cf906ea0db43c78b9b19ce32ac01f8f0300c2147c0478523025604c46818c71189e1074071827702161b6c3c6874706b11b3e3d286ce8ddf0ca4002836919f633043a481370a823bb404785c5189e004401f803919ce2fec39e85130a4e14842918cab19fe340c0aa81f50de601846388ee702fa1bbc3d387811e0a3bbe0e384f3076a3c4a773c26d02351bce0aa805f01c609dc211817d0de61e3436d810a8e7b00141b48cfb0a82171429f84ef09fa33f40e383b51dce1cf43b887850ac615147794749998233ec5cd87490a4e064c65547498e922e6a147c28f19d93bb60998eeb8076023a774cced0e9333ec002836f19ce1404682428f851e1d22773c50119ce13bc01a83409dcb00e45fd4edf8d2a3b4e25884c2851f1e3c1478cf89563033c048478f800a33ec1ba836d17363c84673428f99aa33ec3c78eef19f63354147878f9562340c76984ff0f1d3b4e67d8527000a34161b4853e8e531ee439482be95633bd467d428f99f6149c66a800506d20a3c4b2cd031d96))) (q (q (ReplayFast.packedGroup 6 0x18f46748d0b1986342428d83af0b9a16841aa463d98da18f46708cbb19a2336c77883af0b9a168231ec6410c7e347c69184ff0bba14ea055c4c918de336466280ab18ce3452055c095071e33ac00286ef00b60da428d863d06aa344c68b87450eaa31dc0558e6b1a1e0ebc1f54c7798561bba637cd071ce2319e3ae8ed8985b120c24683da98570d3c1ee4c1b89b616123cec41d0ef91bbe04a879d09921bbc678852700ce3bdc0c2830f02b2306c320863f19e633dc67a84ff1caa17b429d8697067a1a544294c1b99a633b463746ef899202541c586ef0b3e3b62377ce710dde3b623cec79d19e20e4c677479d87120e2c683474b87163312378cc270d030e4c61444c9800a02541b484c9183630742f98c231d7e17342e58c29185631b461645f3871630a2264c6f100b6001404a83690be6328c6578391194e1a041f787530ea238ac0f18355000e13246598c6d06720ebc6584681800a17342e58cb118da32ca2f9c0050de217cc04a836918ce0e44340805b1a021d2c37b851f03e61d143ce8c758eaa0fbc2e685cb18ea05346368c7698eb053463c46819a021d2c37b8cbd0d020ebc6638bf70a3e016c3ce81fb18da3322633c09506d21bc4680874b0dee147c02d85f3198a07cc3ce8ed8985f13cc04b8033038e0294718835080b307cc02c809700660ec406286d10d9e1b2c3a880a5043a0faa378c0950de232a41c58cae8de30254378838b18de02542f986f107260e2c1c880651d6a3b42378c0950de233c41c48d068de31bc476c4bf7829a31a2378c7b900b217cc04a8369198a07cc00c800504da0a3468a851d0c7605f46898d170de21d541f78e6b01563a0a3cec79d02f917ce04a808717ee30bc1c9838b195a32a43be841f083a319c65b812b194a19042f98cb4985f32bc5fbc09517ee04dc0988c2f07160e447684c6d8a4213f42ec853a985f2fdc0958ed897ef025404383690f720e4c1c583911d2a340461787450eaa0014340877d07de0ebc2e28bf70322172c66d8cdd09fa10325fbce0517ee331a617ccbd032233423bec77d11b930862e28f2e934f269c63e4bfd99ae0faa340cd010d020fa25fbc5231e212fd618882de934f31e463f829b18f5097612e840e8f3712bc2c545f38be632e23c3c499082117ce14d83dc826717cc31b4095812a019c09980908b431a041f543ed81f203aa14dc5ed0eed025604a8c1d1dce3bd46118c1b053634043a28755000a0f74290879b07dd02561f68005012a0a6c773814d1c0d0fb67738ef5012a31ba1acccc30842333214dc133000a0a6c1ac8c1b00ce1e442d08c2086b3025414d8c19000a01746148ef51846308428f85010dda0ea43d385411862171421183590d020fb214dc1330536019c048c08f0072036c04845a1807e023a14dcee50536025400289a7029a1682376c03f0a020d322d0c05b0a8217146368c67007e1404781851f069a1e9c29083a918fa31e41f681fb0ea21bb40f1878702fa0d6431085a0934f0254637829b82660254034829b0f1a3b141b3851318ea015c0478039195e2ff404b8d1103f6345406282770da63b223d3c5230a7d04ce3d38eeb026604dc5fa8c17183e2fdc61485271d96099c6178245134e39044d54bf7983e30740c88c1a97eb3bac09b8e7b17ea00e404a8ed91e1601ec5fb8f2498df05346374f0b9e4e053409b8f1a9ddf16cc0c24eeb9cf63bac61180951832309c20f87a71e153b7601a8edc9dd73b9c73d87a71dde01ec7758bf78a4e06145fb83dc9dd7025473d8ee71e4a04c44b28eea9c0f381c6334f25829a3c6e6358c67032231a2639cc73083a31f2777c77d119d3ba645f8109119939ee04a8ee897ef16cc2a047a7800a2fdc04a87a702663ba47928e7a97ef2fdc78d8eef18513c9e033808c9cab148c72a4f0582b2009a5fbcee517ee3bba775c3dd1c9a1484765841297ef025478247b98f7233625faceeb02662fdc5fa8149182d3c961ee89651c9a1484787cecb082d2fde7758095026605345fb4ee980d21e347744c6d98de0dac6364f0580d21e3476c4eeb9dd63c1461480050f4e3c3a78dc0690f1a30a2782c0051dca3bac3d38f0499af1d5439d47a78f4e01a43c68cd71a0d3c3e613809518323bd4611841f1e171df44ec4f059dea1df406d88ce98970d34285841297ef2fdc0a48c4a9df705346394ef98a0e1e02738ce7119b13bd6034878c9de714841ee4eeb9dd601a47738eef87ba14847814eeb9dce1e3401f8501069a127c1ee85210a7217643c04ee99db230a2773cc291dcb025476cc14d18e93b5e0a68c6a8d9b38ac19d41ed8d9a0d4204ac09500ca07b43c68ed69d2b32a46698191197d3086611836b184107b674a809580ca07b404a4e959d2a3b5e04a803f007604b4768c9651c9a104274ac0950022019408e80651d8a001404a8011007e3a54096808119ca233a74ac06519ae3a5408e4ec98de205f274ac12d1a0d39ee73d8cf099af0ddc6754095812a01940028e950f1a023c767812b0efa335c669837113b21074670875d1c0e329275fcebf1a013b1629583669d7f1a041f74e95812a019466c8e938256023a741c5cb1a211e6e2e285cd0f3630aa73dc36b19d539de283834c9ce318fc68a4e6b8b9a343a726c47d090a0f6a720cded0a8138167208cc29bdb1a84049409580ca0014046808f1d9e) (ReplayFast.packedGroup 6 0x1f026ecc30b0641375618582129b9f188433b4dc5860236ee30d86769b57088c3944d91895a3642687cd0f1d8630426c8c4530981356629381829a371d7c3e04d0b8a1a05b2684c7af078a192a620cc41029a324a680c40f009239da67bc5050c26138c2c24cf586120aa46f74cf3808e05aa677c30702a219dc0828ce98c2a0a5a66ec50302d9335e18482ad063d334e0938eb499a3140c01e816e996732a41c58115011d32a61c58ef4993b01ac6fa420980da08220c3c06d030d3196287804b02dd2fbe021816e80170e1c2a0400780162fbc0038d9118ca37640cc8c9c8be7011c61344fb89f617ca653c00d02e1327668d8503081931fe468835b11bd31f63ad842498f70c247084c65800e37642ee8de6886710cc218848e86ff0f441bf4c478eaa1b12613c503182709640b84b8f89f60d425c6c229052d1b26280838d0a7d016629283831d95001e6f1800b17de001c6ec86c9171a304c0218058971b3764014800b17de36440c9819d033235646d58d1b19da012c64e8dbb00a201e436287551b9e172c1d883ea94b714941c3853e8efb149c29f46c98d9237140058bef0fa236ec1bc8dce8d93002c5f783731b9d196e299818481a3145c02a802b00ae0d52003c00b17de001c02ccd1b03323642003c00b17de01646d580071ab2064c6c8405980162fbc0ce8d90800f378c6e7800b17de2e3c5c68dd90a0630640b8804f00ea01b412c8dc5188e31941b9802d000e015e32d80788017034463d800b0072034452d8dab026e3644047806900ce018c6ac818b1a3637642818ef30a7d002e6e780d114b636ac09b800b007e0e3c727400b9b22304c3be8c9d1b760c9c01983b118fa309c623809700ae002c03480671b8a35641b5805880171df464e8c1301a2296c6d581371b2210ec0478c65007a038c68d81530386002c36480a4984f034452d8dab026e018c047803d184e346a63ecc7b01a11df6068877d18f70e4c6ec477d81a23644767803d0efa346a52dcd9114b6065c68d4a5b9bb236445c78b8d14b606446ac4c798a1a05c263bc5271d9503460688dd898eb11cc222433f89a205ba068c0d1067e346c281838b0a4a14fa379c0ff1be513de08780ea81a337645c68b8f067e346c52d8d59007a140c0b886f31b22034462380d309ee304c19f8d1b04b2052463240d1971a2e3c19f8d1b14b6356401e80d11b2205340c88c9d1b5630ce0328e9294b700f40338c1892e3140c0b740d19b8a25c4379807d067e346c01e8d91171e2e341ca8c190a0635640b880d109ef06446d540d192e236ec1b4833f1a360c8c12c8de518ca13dc01a80d0867f296c19f89718722376219fc6f3067e373c52d80d302be07a46c88c13038630cc4b88c7498670e146198dd8867f364419f8c758efa3272639c3f51d5925c60828dd51b8a111c20f837112e130ce376849f0f01296e52d8c9d1baa36ec6c8815f0de6373c1bb814d188e034c60981e9079e309c0e183b1010e25ba618c499082211f425f4c279b76057c6c88c1303d20f3c60ec1c3076223ca52dc77d1b211bce52d86f28de301943784a5b80ca36445c78b8d0efa346c01e8a5b1b56064460e477d8316065c6ec8d5919da36aa379cc9d067e1bcc6098039193a37546c88063011a02241b4877d1ab201746138dc5083e147c1ab87431c5606446d5813118ca062c68d8dd906460e446f28edd1b751df603186f3182600e4044809902b21df46e283310a6623d40138185061e08bc14b813118470fe4075477d80c6061c6f186f3182600e40468369193a37545c78b8d00be107c28b83570e8638ac6ec8391183236ec68d84fb006e0d441d48e9e8de737543be8c471846018c0508d91011a00fc01e8dbb1a3607a40e186f31151308e6118dc5184f0e2c6ec4c239baa32741a7841f088e376405083911b76373c1e783b111ad30766ec8d591833149c2818ef7030a05c43c7816e982f143c0b84a5d85e20c6c16681ea94b7019409580888f3b00f40b5477d829a327239cc4b31e290cfe0a68c4681a33c5c19f400f801e0342379c3771b9d1bc601f839101191a060698eae8be700dc19f44c98e4209f212bc6ad0d460c5c346424d8a66033c0c24209841614b40c4418784161eb2055c05f0de5025605584c9012a0da42f98c230efa1bc460c805f0d02309c20f82090f1630c43b787471d8e0f7452e8a5b00ce14b40c38ef704da002460b803b04ae0932104c0ab0be6308c3788c190d02309c20f84c90efa0f74033852d030a30741048c290f3a1ce44a7479d8bba30ca340c09501561a02378c0ab09920254378875d186230a4676863f183d1df604a80ab0de202ac3ce8c19012a021c2f98c23089a107c3be4c6f855a0c6a3cec0ab012a021c2f98c23099204b43ae8c270f3a30c22f9c095015617ca633c309063930ae01983b103d92fde0ea87070e5507b61f587530ea238ac0f181ec934f08a413047498a620612118c2311a051bbe0db84ec8c7b11f424283de8c3b03ac01340ab899202ac3c586ef00b6001404a83690c7a0e4c6768bf70e921d141aa83530c3a31cc20f8d0a8e9333b463a463d899202ac3778067185614b477b82891db11686095874881571bbc264809501560e4c2d086150eba30ac2c88efb1dae19040a689a68b4302541b484c90dde02ac1c983910a4e001402d8c7718da)) (q (ReplayFast.packedGroup 6 0x1a7c66b48bf82f222fc7bd810b02f222a42ad8de5126e23c26f2c2eb095612446f2865e9ef705e47bd849d11a53dee0bc88d30d3e23c42578f6988c2130279bc2f31c5905e6478810b1d0605e270ec2ef055e0c7a687c06d0301325e05181d2988705dc0ff4c0791ea0f724eacc97029a310a4a0c5990cf1218e08a82968cf30c1c25586788ed7087449e816b1d86011c603814918b505e60bc876b12e5218610e8d8c8ed70bbc4d582f305c227742ad8757034b18043d787b10e321c1c1538f8282f325cc0bc854f0ab615740d2829f055a26ec17f89d513ba128c35a86710d2617e479b89de834b05e42ae855b0a9e3a644ea899113ba0c0c10c81a905d2128c7d0867113be12ac2cc86790f761c0c1cf83cb014207343078161135505e60bc81a51d320ba44c8886310ce2754181821903521dac4ef8fa113ba19343ab87a90f623dec39487070b2208840e7815f02c20e7c25b89ab07be098406680c901ea03ec013476b84320c0c2558940834b05e415782ad135626ec11189d502c20b8c2e28541053e06944ee87570c0238722c9c7190491069610e8d85127a15f40b641798ed60a7c15782ad135626ec11182e30b8a15041d480a310c2219410e81611ed2075c68780f10e0a1c0c26986fb0e321e5425081a5033e09240bc817b0bf2180c2fe80790cda1b0c3498e570ba2164c4ef476b9d32264417480a3092a3dd438087071be21ec4181876b13ba3e847cf89de9f430c34349831e9f3f12ac7aa424f85c60584153824e9f3b02840e64f81892e156c7c04f9b861638427ccc5411b913b8626e8ee09f2f0c2418d4f798926197a4a0c5990cf224fe7bc87be927b087470f493b8c9e186c11187c30ced24e60bf82b28ba708642e948f1927a042c49d8941060e12ac4788f95127e1d5c3d48df10cee186471489389f2b127434f8e36928324ec4a08e7b8d321e9249ec93d1276126473d893a9da71a647694de98c0237a2721c0c11c853e4e3948701039d3e4618589929ed30b8c11182a102c2091c7b481d69f1f333c6c98f8d8a1205b27c5c1a91f1305dc3954eb58c9e19344f2472b85fe0afc39587230e223ad27c3c17703f93e1611e814a9c3b38741244d9189323642059c55b05d6180405987af0f621c643838f83843a05840e782bd04913e067bd865e8ceb166433a4f7f819e084a7bec223054609227bdc7b11ef31af42e84f7782da143428486709eeb06a410c81d29ee712843364f7182c209227b7c561092619827b6c4930ed53dae1cf83c69ed31c6438241bb857a06ec1244f678b66033c1ef4f658d3638da7a8c3a71ea13ae60bf8eb89ec715d42b484ec9ec3020406f424b894e092a637c30918dd3d7e0d78f5d819e08327a2c6011e893d6e3508ee687af0be41eb4f59893612fa7a9c0ad1ea53d5e0d780cf0b820c4c1094f558b3219e27a9c0a7004d3d46064809e9e9f11fc1e54f4d8dc60542727c1a71c9d3d2e2558dc49e931a542624f4789621a442604f4584463afe1738ebe9e870bfc25481090c3e054413e8f418e461b9a1ebc49d07ad3cfe285834c9e7b14b40c14f3b8b620c4c107806d04253ce62558dba9e6f12ac799c61b0cee379e6f386448217042c4e484991e653cd62d9820e9e67042c4e4893712513cc60c78d2e9dbb05fc48fc0cb04190f5e34d891e8497186433b410b85e2042c76e83d7061a37d4766831b0642384414f82ad0d2626ec17f89db1356277417382230c9a092c0d381af0d5e2644386872102ee086c75ac279029a07f2125c9dd135618041738e0b0f5e1c641e2824b0492192c076815f089a079c0f283c1016233dc20a43d787ae042c74189de9c8337b44f18e411d693ca6739830d09621a242948e489dbb233c1788df51db93c2e0bb8d569dbb0f5c46a4ebf84961c643d7865c87af0bc41eb8edd1e1633fc18d8309137626442e28ebe87af042c1568edd1376042c15782ad053e3b741eb4ee985e237621ebc4ab060e26ac111861b1dd619dc4c887bd035e0c2c39183c504f609f43248175020a1134107820d07aa0f5c0678ee91e4b0fd42214f0b9dba12ac183810b05e23c2c66b832101260c2c14f82af137626ac77589909e173b747928edd02163c2c15682af13763c6c4ee4f258d3a276a785c9dd1e160bc418d830913763c6e2558dc50f761eac70589aa9e170bc418d830913762774178831b059612ac6e287bb0f5633e477dc0ff1deb17e41324ef382ee09ea775c2230c3605dc13d87230f7a3712773c46109893b9624e8e369dbb3a0c0854ed993c226f44d68e171b893b5e08a845b088a3b4623a8e809d93384407f82cb04c93afe2a08eb584360a946b44ead81fe0992741c499126f1184740490380da009a2e9c5990ba5226e22d83650226111a085c93b021624f41788df512820c1c255889b0f4a0bc46fa894112061a7c49f82ed092e19e43dd87ab0cbe153c2ac8937093202c43c049038b22166474189029d2b1c44392410b821624ea48fc5791c59042e17886a106420c2448f8ecd0932364408580190c6a24e40848ca09d2715ec05881ea9d07033c75545d38ba619e273dc6a11c6d39c611181770e561c440ff4e6b85e63762727c15f03c938c63dd87ab0e69381e13482d303cd381616681e69beb0c3434c83209bdf386432e46478c8e379e1e287bc9bcb38646e24de38e66) (ReplayFast.packedGroup 6 0x6744d6805915762e044d58b28935b0b542448a31149a28f44d5c5030a4e0a3c4d6405988f61234405848309121dec16c82cf0f0a083c1358199033a01641e68213058e07ac4f281c7135526b627689618ae617da02cc013002a0b54244804b14622acc55285270a020a3c27685f71d9601641b480d1155d09ae16c82cf0f0a083c23d8483091a12243bd880b0026005416a826b135a0cdc4b08197143e283c2938501051e13b42fb805907b126b613589fd038e0b1c16c81eb059e1e14109848d08f60f3450983b51357033c455426b85b20b3c3c28213019e202c01e89ad007e0b1c16c81eb059e1e1410789dd090612244d58961032e2cec58c878b19da09ac5a28a8f166e111421088ac9357202c01e89ad007e00a42e489e509e615144d5856293bb2954513803b150525864b0804b007e28124b0ca13007a2aaa3c2c78512c227744f081850a4e2aca4eec9610f0a27840cc81850a4e287a4b0c78512c228c40c58afa92c311ec246880b007e0f3416382d903d61e1457189ad007e17244ee8aab076a25844bd81f5167e2a6a4eec03f03162d8c1da89dc96c722ac04088f295c72aec0c58ae28f0b202c023878514aa2a0e0a48a8295c72b8c7328b808f0b11ec2468147028a394c1e6880b007a00a416382d903d61e144fe819315f728d40c2852714991e162e481c715f60ed4279877312c225ec3c281f51c960d4459f8a0906f22b5a59fc1850a4e178a57dca130326277656881850a4e2cea4d5c7850683392c1a0480b858e0b640f589bd13560b1c16c81eb028a0b3c0a38afb1c8226b44058b63041e0564013832f13ca0cbc52889dd167d2d9e0cc8a2296c726b44058145028e20045b18b67171607d456f815918e12d9e400880b091a0514241814707662d9c1ec81f506623c1456b4b63900205140a38a5114aa07d451a8159004e0cbc4f249ad96c626b45284e41891a11ec1e54b638386071c55b4afb858e0b640f5848d08f62c1457d8a3893570b1c16c81eb091a11ec4d58b0514722d8c57dc3cb153e072c40583b315f52f5e0c78a0a96c70b1c16c81eb13792cce2418a4186620f6a4dec145028e29024d5c9ab058e0b640f589bd091a11ec1e58b33146a062c518897114992cce0a28147038e202c4f283b31ca62b5c523c18b00091ac61b486b0948305bc0ab84d7004d202e0a281471012202c01349e593ca0ecc1d78a4093cb291c1da8b3293c722541c889e193c2062c0cc8a0893c32a6c0c98a0493570b1c16c81eb137a05140a38adf1356009c0ab89e093570b1c16c81eb137a2b7c4d589e183162ada4dec48d028a11ec0a38159004e0cbc26b83cd137a29444f0816f156d27861978b3f0386202c4eec3b116c526f623d848d065e0f344de81c510162774526847b091a0cbc1e681c51016277426b8f0d14b1277619783b507662cca4dec4d7065e26f40e3880b076a05bc55549bd82de28c2400c145028e20043ff8026935b071451849ab89ae05ba05fc4a105ee02fa2b9c25b02d9159e2b3857309d9181e2838505081d152e2a5848e8743056c0ac820c83af15dc25183f508aa0d0c0eb840f074239e21b0c1b504250ae6303860d09d9075e29a8361072907460eb82b903a11d36259874d07c526461b5837917ad24a6066836507b9042e0858991125126561e28648932710cc1ed499182163a0c4e449758e32093a10ac4b50d11084610a82cd042125ce06785b3042523c610b81a903a522a634a82758b6209d2431c62d10c50b86060815084eb0c4c345426d893a12c434884c282f312747b2410b821623c40bc826d05c20bbc17982c505820b0c13a8973135a2784300897502c20a9c4548993042e35bc6858cba92e70c6477348a993c226b404986991c16278c3d484ab1db21b8c6f88cef1c8619e2136c10b11e205e413a88a9055e09b46f68f911c2109b6478810b02f209d445482af04da31bc6f689bc84db07bc478810b02f209d445488d3055e09b46f68e411ef625d2469c30d0d323872467c45b098922a608588f102f209d47ad82751dce1a6434f89e3095631bc76c47b78e3e1c52170cf5b04eb25cc467827505860b0417082ef135627743db89bb055a024c15689db0d2e382c4ef87a9060e12ac45447b79356180432682ff0546088c78d89df13b6058424b82490e2a1c6439487af035219844c8854f0b621a5c2f24275919e25cc63788d304ea024c190829f055e0bec18589df137626444d584ab1dd509d66378275054a26ea13acc6f0f6e0c2c18b89bb18de3ad47c189e5132a0bac0d4821702ee3ca43958d2504ea06040388c849f07186c79489909ef7186c1528f29842e05dc6b88d2513b314c40c147b798de0c6c708829f13560b8c4ee89df13761804255822302c209243db8dc491a73b344ed48cf85e6233c18686930641233e4b989db05e631bc34e80931bb20c8415782fb1356277c4c889bb034b0b8c25581a4917f1eec3d58efb0cb922e61fe80ea915337c433b86150c320a5c08a89d8834b06a449d417982f20694467489b86ca163a0d2c17911e2042c454889b061a1a6470e88bf11a60ba42ad8757034a22e245fc69905e612743368f471bca116c794489b82f223544788179021622a445f8f7b055a12ac18387570f5237c433b86150c32233422d81151136050409e803b01193dee4698de585e6)))) (q (q (ReplayFast.packedGroup 6 0x12340508a091446120c06083db00d20132504c0c1091a02842418a031d1600a2501cadf1017064c58247eb80c601323bdc7eb0ef6202a500c49705da197a4ffc1090c422a52405c02900de202a4fec145028e042c04180870fca009a32dc0750cb51fae3f5877b93fa1764014848d090627fc3bd8e8b13c927fe24684831d1127f62ec802900da018c3bd89e595b6064c58047eb891a120c1ef477b805200343bd89ff00da287c16382d913ca07ac3f58a0a93cb287c014877b13fe01bc46d47eb92e227823bdc9fd141600a4006877b00e228244f081910292287c5078c2714011dee0a68a028833042c06ccb3b01b22d3a126c4d709b2009a06cc36d16e500a602684190052056406c8c6d030e1dec0a28147185a0cc4013803b04991dee06c87eb00991dbe520802681b31dec5af80290832056424681450906051c06c803d143103663b7802908321dec4f2848d08f6056442e83c905b20b1c16781e51016196c1098a4d1676033c06c4a19804e284e19883d893cb06e44f289bd807a26f24f2ca4d03862aca3e9c34f07b11dee24680290832013424184fd0a4e27941ec441988321dbc44a87d3009a1dbc0148419112a1dec27e880b13cb0e2c29f485d828a051c197803f004d21261b58b3a8fa7013416382d90832079401484fd0ef6244c2ec8e8503b9106620c8147028a394c246847b0792055c014803d004e21243b7804d0fa6051c0a28157007a009c198848d09060f643f5cc6d14991f4e0a3814502ae00f40138e530a121f4c568803d08f612243f5832302e2096420b47eb83222c623e9c3b106d61f4c42e80870fd521261988029058e0b3c5228b2f0762052453c87eb109204c418d49ab82ae00f4013441995ae00a43b7814508f612240a3818b03222d7c0028b1d1ca617cc191841680531dbc0148419009a236e246848311af31b41ec4419949a287c5af8b4f11ae01541b9802b028a051c0cc8ab31ca6106459d48d7828a051c1d889e51675106620c807880531dbc0148a1f149a051c0a283311356056401381991566011c126c14914f900a60268c6d009a13f40a38145066226ac0ac8027005214cc3b7848d05b2120c167847b09121f441e48a270b3e196c52d828f042611143c6824d1426235c29d85df16dd235e1b488d716862cdc5a28a8f0b96108463f85df168d235e2418489088a0b3c34688db14962de41d888d691b70da416784830d1a236c52b8b91152a0ec42e5805107d6311c03c48db86d2235c1d88a55145e172c2108c7f0bbe296246bc8d70c32236a509c48309121114246847b079227f450c8a131406287451483b10842235a513c76f009a289c51c85df033a2caa51cc9ab0a663c440264a27809a13f44d58533144e14ea51ac1e509a528c63d38444944f177c51549ab946228244d5804d09fa1dbc0a2847b0912051c0c889e1144e283a518c04d135613f43b7814508f612240a38193033a27845678a279ca617cc52d8410940b067459049e59ca625824d5ca1f13561dba4eece3b0b0d26b6293853a9357064c56d480b891a120c1ec477d8a8e1bd23b7c77d1601097623d84890822051423d848904ba040a02bc0570edd1e160a2814709d23ada1e1c145028e0f0a3bec04d0ef613f402cc0590a751dee24684830d9b148429283d88d770dac08544198d9a1b0a1a3c4fd0a7d0cf61be810a80b3177c58a404d901601640268af3009600fc54f8a0b067a063c5808ac90a020e343be433d807e282c0258a9f009211ec24483470826063c5808c771591013602c8a39160a202c02681cb153e011c19e404d88f6123419b83cd00b228e458283b509e6202c01482c705b207ac026803d008e282c35d877b15de06545808ac90a4e10644b783510e7e1b1c3c2838715ee015403c4785866e1e123bdc6bb0ae714342b946bb866e1dea026c47b091a0cdc1e6805914722c144058029058e0b640f589ab1416013435d8a0b153e066c57746bb876a13cc4d6813502522bfc545837b00a21aec1a849ad876a23ca4d5c03b067b052453940d9876222aa02cc05910160364511803b15020524528426b826e2ac206cc059058e0b640f5880b002600545be8199156e140c24682d9059e064c0ce8adf164a149c0c2826b09da15340c3833c814b025c0524059858e0b640f5880b00b203644d681c7091a11ec4ee83cb14320ecc4d549dd935a00fc01d89dd029229d24eec47b091a00fc1e6803b007a071c1da814914de29ec2e6897b031629c42968eee935b27f401f803b149a14843bd878507263b2a3c2c47b0912104206cc0d900b227745268521149a202c0098015058e0b640f582cf032606640ce8a35146226b40c285030f0927760c98187146925860cc8ab281b3123423d83cb01b2071c03b82c705b207ac4b089ab81be22aa4b0c3b316bd03660cc80d88ef711ec244841681b3036403b89e110160b1c16c81eb028a11ec24481471ca6011c281819d0ef615cc20b477b83262b3a06cc19d00b214840e3880b0026005416382d903d60b3c0c3818501b2140c3bd878589c60cf206cc18700ee0b1c16c81eb091a11ec1e580d9000a0ecc455477b830e148400a8145028e394c28186f504d6298c58c83b51a0a30ba135c2d509120a3c4b040599016004c00a82c705b207ac2468483059e11ec16a84890ef61e14107826b0332) (q (ReplayFast.packedGroup 6 0xf72559cab313892bfe316868c95f716bc34646758c3619d2368c2cb0da12bde1a7842e8b7b16f47364af38af607a2577c35b072d2b8e15582290da12ade25082f7156d2b7e3078a3895b735646b44ad786222b462d78a90959f12dc78a4ac98aee1ad2562c68f017d2aee17b857709462ade3078670956705dc4cf4aaf808a1042555c06300d604ea552c35b07b929be0ae8a6e953711cc7a74a9580c60232548c4b70d152a3e0a2822b1c012a3622e81408f331e6467c4a8b81fe09820fec2bd03f92a260b28e9e950701c40c24a81893e290253dc109129929e607a802694eb08b42fb4a7384c60994023816e90ff21ec43f84ec92f3156c4bc4a71874a1532537c22b004d29a624f83431452103a532c0ff147128ae3158a2a94c70fc42144a61893e0f1a52fc20f14b2084a3f5c47b091a1fac1e546ef9c1e1bbc16f4a5b808625c252cc06d1ded295e26a84d10c6d284e1998a1294ab059c0f44a51896e1a12526c1771a71292e0338180948b0af40ff4a4186860f1a51ecd8d1ab234e251cc34308c61052518c25105bd28be2de84ec945718942764a29890a0f1a513c5591ef1288e632816f007a0e721afc35f07b916962d285ab09d9287625983de943306bc0f34a0f8b4e16b427645d3860a174a505c3011e6528261b58c2a83770b8c0dd4a05860a3d52365c39f0d95218e188886281670a9c05940d186e603421f9c32d07e51cb6196872c8da712ac36946cd86021b3225ec4af097927f624d878093c700dc5c749e185e63e824dec37b1df926ae0328cd292c30bac7b74903893a3d1a46dc33114151bb61c886ec8f2301d43c848d7809637f23bdccc107820792369c3070ced1b4617b80ff0c1e0992366c4a71b9d1b2e77c83c88d671ab408f44bd893612f2341c69d1c5d15a610782130132240a15dc5830d690a0618985b10d0d09fe14082bb04fd133665484b307161bb424f83f507c1096624f839f18e5025e0a28147012d0936058858481c7112c2618466814b15ec05b409782ae010c013405989060b3c16a84890bee198c344404d809a00ae02c809713ca029437f802900ea016404b80a50dfe00a44f2806d005502964b08b008057025c246848300560f8a04bc059049a287a015c54700b20b5424489e50a5a15a467d86cd03322d3c5328a9115660ca402a85090dfe00a4526801d001a00ac04b86f502e205bc12c825b037229f42fb80e30e8207bc06286d10da61b2c35987450d8a0294266868300f20ea459d836919811b3602c8b008ad3281458040598ad213f402c86ff0ef63cb22b4c48d09061b3416a848900b21bfc014800d12e213f40b8801d02ae14ec2b484ed0c1217da37fc0430dfd0166126880b0a4e01644248a2a80b3093440580590a4e2b14424c4fd1e11016629384fd03320162405c9e115922f5c54f47cf808e10523c2ca1f15b6063c559476f969e0dbc59d44198ede2d7a12ec1150279093612e8419049a018c3c28a8d029a298a3c2c24d0832019c03188d7029a297c0c88a608dff14240f0816e849b1064167825d058e0c6c16c848308f60b54014803910160f0c3c2824d011e02241b488490f9e130c25f839308b239fc77b8185052e1bfc10947cf90a627f2126c029007209341e1880b059e0974163831b091a051424181470f9e009c0ac8e7f13560e4c46d47cf859e0974163831b091a120c1988a090f9d1066167825d058e0c6c0a2814700ca00a401c880b13c639fc0ac885d004e0cc43f4812d137a04b4043841893c701940148039091a051424189e3023602246598a0990920f6a4f1c065005200e412683c3059e0974163831b091a120c09688db1357023429e88490bb20f7a46dc48308f6021c25f88c891af2a240c88a8a84bb120c244825d026e04ac50488db02b20a3c42e844511ae26ac3c88418935705640a28147010e02141e180271dee0ab43e748d7826e120c0958489051e11142468ca911ad236e12e812b026e120c24488db135613f41c58a31195126ae50488db066226ac73f48db941205140a388db13c6394c73f49e39412097409b8c2d1092236c4dec395011a042c01f80d89093034c014480b83c226f23b7c849169d097612e800d007200a2126c145028e093212eca0913c6202c04780890052034c3b78e7f072609723b7c48d028a120c0a381590edd278e4058a09011e21740ac89e2941312342418e8c93c70e444f18b0090171234241850902de078474680288d070dbc1aa404d891a120c40583db009a29445048045065e1a0c55b8a0b15be062c5824a0b828a051c0ac8075004d2826341847b091a0f1c0268a51141628245114a0b85b20b1c0a3803903ce02f2504c683156e06645824a0383ce1faa405cb050d062adc0268a5105b20b1c0f387eb01a62d9a3f5c48d08f6051c05d80b5008a0f1a341c04d14a212340a2847b028e010c3418adf0fd6394c1e38e9d160a280c069880a940701345288147008612340a287eb02ae2ccc01347eb8fd6123424183db160a018c511868303262b7a405c19314451fae0348a2314061a0e24684830d060134528804302ae12340a28483028e009c19883db009a29440a38043091a05140ab80270662120c0c383d8809b02840268a6914121fac4058a2281e718040794a0995be01b401447eb809a29a405087ea935705140a389aa809b) (ReplayFast.packedGroup 6 0x3582597cb1d165e05b443d898315660584657487b81663c2c4b5477192c602cc4cf4505947a047c4ce84b719fa0c0c18686890c2a164428289c31fda0a841118ef30e4a1c443308fb71301198610b8c268a0b28f408f899d096e33f42da85bb061a1a244aa82ad19ae278417889f50c02125c153887b1fc6260410b81a90ee214144f4897901461982282c39f1fc2337c2828a6094e30c0410e82e30c9e39c251ed00b147a26cc4db89a514e2259c7748bd7130d29c651e89b3136e402c4d2821d0c3621845388d9a984f06a40ff4a3da0163ff47758c27138e3cc47af8ee91342086c51e4f5f82ea05dc4d0830b1ebd3cc64e3822305420b944c28161043a02cc4fc82f31fbe37645508f8b1341311e7ef8cce984f3bac8058c4705e2024c774829f1e62309c7c74f739ee6282a7c7cfe513153cc67c78bd71e62267a7c7c9c5131612ac7fc8e0a97af086c2cc8bd6988f3bac8058f8f05e63f7c6ec8c47200e25ac4b184ab20193e3e7c790011e52260a7c7c9c512d6156c0b0821d1f1d403e10d821d12c53bae80589f713863f7425582a11e5227d41798dd91dd62672806c2a11dd5402e80190051229402676183cea007400c802c2ad01253ebe23d8faf0099400e80282f32005401e0b0821d199d3f962cc821b1b2a3f946c6500592aa400c17888f72003058410e9000a0070c241905001999e3e3c6328f8d1d860f3c4bc4fff894239e43364db19a1636c27d4cfa90e013ff64728ffd06160c8477482f311ce22f405988ae9ffb239447488b50b32086c6ca8d8d1d6310342908eb09ff7281470c8a269ff338645024ebf8c023afa7fbce190cbd3fd61118fda9fe70b7c141820c9fe3058466f4a7b94f6248a7f7c50d0c25003e031800f01153fb6599899c9fd70c347db4089807a0222752c30d064139fe18086211cfe3a947794fe98a9e3f0a522c177054a29147794bd79b2a05dc5eb4fcd9f9a3db235cc1090d713d0611182a109560c1431081091de63d040a84fe785420c147754c279ee6309a7f2cc6d081a13fc3354fe382c226027f0cd0b1f1a3b0c46b83cd99e60f327efcd0b1f1a19aa738c599035239c20fdc1fb1a710ee629783b89fbb0bfc18389c69fb706a417186ae9d6f124c39a47938f26151c7dd497992f227ac4c1855d13e925e675b855912f13ade75b898085770be415d4fbd87ea3ef27ecc2f905bd3f5e28485849fab0c4425b8fd10b6a1a327e9c56d0afe28aa6d5c2fd1b5517c62f886129fa312dc2768a2b0b761a322fac5f507fa08d27e7c5791e1219aa7e6ce191e953f2e4d482a313713f2607682469f8f088c1244c4f88e6313a2fbc3ff0bed3f1616a8d029f8712847164fc18d463ba27d3c5790d3a3e9a73fc4a71cfd3efe32884a107ea115c1bf84429f7b115c2094fbb89a2170a7dcc22f052d3ede17883209f6b187c13f45938c5a039215fc593057d3ece25489f29f5717e47d54fb18bda18ca7d7c54f1e6d2bfe1888afe8bfb17f430184ce9f5b14942764f6f8bf23dba7d5c54f0cd13ea66f88a049ee717e47b94fa789423cda623cc4713160c044d04ea78a9e157435a89ae9adf05d4060820c93bb35bc2828d6a8d730c043108ea70d9903c607780f10d71141628289dc9f4b12dc08a862d1db53dee2848f7a9f4705fc1064fa1845e0b7a7cfc1af1c1a3e460f380431f07140c0b84f7b807a05c27bcc7a91c153dbe0af82489ecb382c70c824a9eb713fc29d84dd0c251dc646b877119bd3d5608a84b31db53d3e2938a589e8f0fd430a84449e6713443094f3193423ca624b8e319c623d2a60bc04b182d3c6e27f86129e1b0c2c18e4ebf892e3afa784c1eb03ce3c160218c78816f008400980b69df3183c77c4eff808601041304b5f9dfa2d7c4e34efd8c36187c4f94ed98c1e03fc76c8ab6945f0c2c34145b78b6e28ba77cc2f714e619c2777c265008e098a76cc6ff04cd0f3624f83cd090a105a75cce89007a09824f1c36913c53ade2b089e89d6b13f45974c07980e0842271c4e309b618da71cc3431c713a760ad8159041d3a2e25a868c9d1309846e7816e9d0b3b040ea4e7f8c4219ea729c6571dfd16e62dc85bf09d9393e24f8343081d392e27e853b1c87136c2c34c2f985e08425c8cb91042539062968ef69c77128c2bb8780954b2a944e44e0187ea105c2098455078137f61fe848e97df373c5f782609b9f098428682648cc30bac0e98ec10cc129ce131850914e5341625085770ce1334e07c826495a30c345684cb38352073263fc30d0d2e387263bc69d063d31c61d789e2988f0bf418289c6985f14c43194ad18d2e2b425a2c52116892e062da8b80985733147988bc8984f12ac5054bd79e7a34e25d6c0a11c9d2e462df8ef704192e3e0888eb88ceb0bf433a4b8b97a634e40c78cce970316ec15c4b7d8d3a024a5bcc69d017d29c62918a710c652dce0ce81931a7d2dbe0c88bac96cf186c6cd4b6386ba0f725afc61913812d3e1148292814b02940f24b47881a14ec5a2c5230d192d0e0bb82a51a492cfe1ad8b3b89660f6259bc2d303c92cce0bb89c2965f14ec20685230d0d2cae3e086d296530c141254b258a4618dc538c4d50a7506ce0d98a70964314a47708632963b3cf44ec86869633084c106852d162b019c77b4b0589660c443168afa8e9b3cf4582407180e21d32582ccd51a1e))) (q (q (ReplayFast.packedGroup 6 0x28245448a77077217a4019c0a105b60b240f586550ca62dfc53384f30066071c0c3873712fa2b740f18e91083618643bb8b8696832a242ed8b889413016c5044b1f8cae19447eb416f94ee0d3c32b8651167a140c0b78b1f168105be0b78a89869e3cc20b7cb850a9e2cf4281865705b6195416481570a4213b400a816f03d62cf428181570caa195c29084ed002a05c40b7818715a629dc16d8af5032628540698a88970b0d3c5aec48b1bf12d3609b8394967314847984b358dea3cc21dac65316fe3954003403380660ed258fc5850bb23cc2521c6550ca614c414586328def011c60943ed95da064c58b43b986d21bdc1f68cc10772290c1b9836f1669290e50d836b14290ee637b836907da33041dc8a1716620de45a543ed94860da42408a7718ca13c429085410af60fb253bc48b08f20f2437f83c694871bdc1dc8a2116a20dcc5b046f78dee018c24083b909160f6a37bc03d07720da40478a43065e135c26f817106d20b2416b8b390dee3b2c5a88b3d06d62d82521c369007a023c16482d714862d3481a8c1694870da401e808d16ba007c04783b905920b5c0ab8b391dda04dc5218f5317de05aa521c03d06d2023c1dc848b05b602345ae8b39026e3bb476782d1013e031c81b8eeb163e290c1b58ad51636064457c4a439486052453b4b1f95fa2c7c0c88ad896bb00f41b482d7090e055c0138b85169b0da401e808d07720b6c1648b3918ca3304749854116ea2d841b88b5096732ce481c8b4d06d62d7281cc37706da2d2a59ccb31166a0dc459c503785b60b240b581710a1207aa5c2cecf1dda03aa1dcc36907722e1453f8988a06b102437b4a7f807a01a40478a951f5a2cf46328c17198203fc0588a7f0292293a5c2c3b91f5a2cf4549cfad02ae143c7f289a395ba064c58149899f5a288237bceed026e09920bec1550bd609dc26786f702f90ee67d69035144200f41dc85090a1a2e145bf836900d2023c19b848b05920b4423c82d716c20f1c1bb83af16ea3b3c776813717362a4c14b8a7f1b9e2c8c5c38273048a268a1dccfad206a28841b48069007a023c19886570916195416e848105a211e416b81571fca0ee42768b870a562d841bb8b751d9e04dc5498297164609cc4c44fad82ae140c7d6503586f22d827f2c6570caa0cc47f24ffd88163ff2819c6550ca614bc21a86309fdf1954328825b1fdd40c62958b509f5b195c32a83311f5940be19883b8876b0ed41a8498996062b7416d82d1041e2e0c0fa82c905a20c6c4c4502d8712042a278c6570caa055c197850f09d90ce627883af06714086286840e86ab0bcc810400186d60ebc279835500020d42815c49b1c6d39461cf8e509e0b096c78250298af621ea813c18d1a7140961c181a09fc71adc2174e918a3e3a427c7cfe313650c761778f8f06392f768128ba117ba06345db5025a04a066c0ca8cb0a04b336c0c78d40a047127c20750218d3e19b26f9c49908a637ca80fc2f30d3e0c8280ec2af1c22406e049830d0d45406611482ab1d59405e179869d159140561898686a02716ec25b83d8a02315f43058670a0170c1c12547c38c9e06a43e18a049ccb01b47324d3b860e0542653c183030213446534adf81fe2b7a51ec2ff147917de11985f69a570b64026854f058e07aa677c4ab19dd15a674e8568932712cc4c9493b860224ea0f6c36b03d92f5626b853e978f0c044c44b9d8316352a21bcb9d178d01ce21b807294f312cc53c4017802e003405e44f781ea13da5e2cbc5031e34aa5b7cb6f1a76064c5ea4b6f833a2dba801cbc11a4e06546b25001881629827fec40904c93fe6240848b07bd3fb6259844287c711f41f1407380e60d9a7f2c53309d93f8620984110c2201141a64d019a023f7e242847708253ea617b86709f1f0b2c16082629f17062c0cc8bb09de7055c7794a8985ea079c54481ea9f03118c1cd4f5f98562c0c12a4bd797ae2c0a798c48109160f6278ec2ef1d3108ae1fc822a9e1715e455b4bd7944206745914b7396e62f5a779c15b03cd1636284858c9dd7343c3a48b8c995b2f140ca8d2a97b713fc2818262978f330c696818f178d2dce5b98bb503222f6a5d9c4a3078d2e766568bb303162e72656c199032632b2753c2cb04d113de1fc84f69d4b3bfc05e4e71815e009a1f6c39f14c21f441ec422b84560fb227bc22b09ed340e31480e484bf330412f4cd38596340a12fc41104be103a304c60919a5381e17a8e0694f33c741ec403b807629e40474cdf826204ac30e4a9580d200f40464a31807a2a5212ac25514612fd6329822917e9309e16982c504d12f5e6978bc9032a35a25d6c22b01ea03aa5a7c06b00da2d3a597c2fd1de50f8e24283e2963b0b9436e87170d5e052c5d68246947b12a4084815090f70e7c0588e5a8ee30f942eb470d9f523dd2282ca3d0a0a26cc7f58967023e261c181882b105e12dc67e85bb0b6a1644186868905d21dc44d281770cc21c3438187ab0eae26d41798ea7064a3dd425180a3135d1dc6174821b19fa164448a82ad13c23e044da4505947a0c347db8505147a047c58e82f30ee22c741798505043621ea58ecea5147921ee8018a3d023e12dc186868919fa16441538615060621ec4e289831566088c0d481ff1d2a09ea43dca3d023e0c342829003165e135458e80b310f625ac78d860102ee) (ReplayFast.packedGroup 6 0x221c26b84e9105e184c30082a31b5d0fae3eb84e909ae137c272887f003a0fac44382f30dee335c6ec883f031214ec1de881e8def1bdc43883eb110e1a4c44684e909ae137c272887f0bde118c22b88670a7221dc31883e50c32373237bc3eb110e03b4199832f066a128c36d880f05d21bdc20b85050cc62eca37bc6db101e0bcc27484d709be139443f82af1f361b3c4f0881f111a193c182821903521bdc2a7866304ce09940af82211f251bde199832f17651b6e199832f0b0602c471243eb81da19641f584d709d20cbc19a849f082e407430943eb8cb213a426b84df09ca21fc2f788710b0a0fac231853910ce0f946e446cf855e024a2f7c8530bde03b426b84e9065e1a0411b86ce8d03132c433882f055e1a02367c613082917be07685ee8d031f5c04381428bdf0cbc19a85bf894210422c6c229055209922b1c22905520c24149454989363a02289c18b1aa1143e265810a89e30c2c2f744cb89e2144c265850e8a2713c41bb836d06d2137c26b83310a7e36f2287c331065e36cc1b88db48a1b16bc31944f186d2137c26b833109e214fc6df44f186d2137c26b853f09e113ce1788ecc89e30cbc6e3836b1b6d132e1b484df17a90fb625a848e87d7139426f84d709d221fc4388559110d0ee626b84df06620cbc1dc43bf895e284a1dcc53b07290ed617783208733040c20a438f8ca612c4704438196de400a142c2850f110d562a385490425096e033843a80af014402b416f98961042068c0d102de32340a68c3c82df0dc462040d1991e053461f408981260c6c17986a280b70dac78b8c708067151c7dd8584800712741aa400180060004278816f16c1000e02d80010a1e11e42438003071e022419180328113016c000800307222c0c044850f065e195c32a8b2303222cd456e400380b60224001800109e2305c632804b1982096c2458481070203fc06843818592120416b848704ca10241c085230a8211042bd83b5164e18fc5bb438196462c0c5ba819115ba14c431f8b8684b70004660805b0112143c025848b0902121c19186f7089204dc068c3bf011d02260008337070a29fa02dc00100b60224549800109e22d442938af903262b52044c05b1312285a02dc34f0cae000419786550a1e2cd4001800109e2022402d8b0716061bfc2908a3b01a22c2a02dc00109e2022412d852100b5096e001819315c22b9437f80d1146d02261a78b391441000e001808914420004632854f05b60b240f5838104b60004278848b09020f6c2df80630d010e060008c650a9e0b6c16481eb1e62096e0008c65070a2a540588cc0811300040b784f08007000c03b854f000213c45498b39073602220b7cfad16710226000850f091611e42438cc107962f5c78286f7089100ce37b841280070004328865300060e34019845f0d462e22019c0010066143c197865502ae1692019c00100060e04798400380ee153c00084f1182e143c63283b905b6122c16e82c905a211e416b815719820f2c8008409016209940018fad1fca14ac2f180331ebd000e0018f308067173446840038002122c2a78cc118ca11e41e580b1000613c41dc86530a4214a446688d50c322e1a001c3b9021600041a18455198100060ab800102de3f9427780031f5a022401983b9167a2c0c01883af06a217345fe416f811200047d689a280b7064c56e4003800600047d68b02800700047d68331011229dc32a815703262dfc56e8b1f000614cc7b1400180022d440448001166200c40198a770772055c281839916a613cc1d783510e761e0c02d81b902de2d541f585c5081905be2e38f1280b70004598803307322d4c1d7808900620ee427983510e6e140c19386570caa055c66e8971002a13b4293805b15aa2d5c0ca825b163502260198a770002055c04485031f5a2cc40b7839916a60ebc79883eb8cae195429084ed10e617745ad439980023eb453b8b1f0bbe2d6a0b7c00101123eb457c803314ee17142e68b1f16a50226044816e83db122c24083be82df00045a8408981120cc40198a770772195c16d865505a211e4243815716fe2cf451086ff0a12293c7f284ed16060ec456e852b1706083c0fa898f071206445918fef081d022619883b90cae195423c848702ae02245108b830a5613b4286902d081d031603483891736023c7678137052d022651080330b8e153c59e83af1606164453b83b908f2121c2f189d7071240841dc8a7713ae164416881571fca288c56e8e1b03ea266202dc5130a42148c2938b5516b22b542a285eb02aa1dd2019c00116963eb45b040038cae19442c6400180022d841a78f310002140c20685dd16e100060b78a770772195c32a81571512000c281852109da00544b88033081a005416d82c90b8a17740f58089075e2c5c0008a6d030e0fb402d8a2c811300545838b85030e2b840c98a2500b7034c74f40338cae19442ec8584800705bc00183af0762016c5bf4003951205bc53b834f0772000c58f8b7f16ba2c0c06081870b9a2b744eb8191072a0e645918063026e02240698b890066293a001c7770006016e37f8a4e80071ddc2e28a8902de0d3c1dc8b7f1606293c0008a67030e2b740c9819114422c8c03180d301122d34518400189e6016c1f581ed0ea61d4400186db1c56078c3678001018a132c10b85628eef2c0c5a0816f0b8a)) (q (ReplayFast.packedGroup 6 0x9ae1bc8377103e2ddc1358a24903f01b4000848b09020ebc28c8a07038a3d9c455451988f2121c21d8416887f071c519417d80022bf45518b0b160e2bd45878b1302a600dc2a283af064e145441f4155801215042ee8ff881c700240718e210a4a11e4243881f206610fc292800105b60b243e888491d9614fc0f384ef02aa214c55e8a9d15722b0c5438aad158207d428c854500ba0c9c0be485388f2122c1e382d705a20a74329818b15b22bac5708ad3038a0ebc4be861b12d105560008acd15fa2c1c5518b0b16262bd458781550a3215141d78037064e20fe2f583410ed1203e5668afd160e016c57a47e980022b34551818f1419038e004854100bf17747984009971200243f48001158e11e42438b1703162bb42938f0e80132e2441f880f00022b1c2408479090e14043d380090d92149c576818f145a1db409b80e28013005441f8b5b1712203c28087a7172a146c3f48a8500022b1c32b86550902121c5bd8441083a214c02f885f0e8e13b4763852715da063c0308a2d007e30cc54c82770011214e5bd883f16b60dc45b8405f9d220d5c576805f19da2a6241fcb890fd211e424385251d96105c23c84870d92104a417ceed1e1d207e3e88ecb081d203e5968001101e2b1a3f4c001158e1fa4596880f832e2c5a3f4c01500022b1c32b86550fd228b40c78b8915da056429384ed0a022d245b887f586f2042a3f4c48b09023a3421d47d79f5e0b7a3c7c015061e06bc114878f151e051c6958eff004e2d3c7d147c5861a3a2a3bec6510ca61a920e8c16103a10efe00a80a91ce1093e00a85090ef9025e00a80970051005612783bf00290aee35582ba8f870bb40a5476f86121dba3dcc2a91cb107ee61c81fb1b291e261858e1a8f071a4c67e476f85522e3237bcbeb031e355a36dc7b90db6065c0c58d3e8db735a40c68d2e8cd70c143e145ef819e08422eac21d1855100e16d84028a7300147c58bc48a1f38647b644d78332062c5da424f849e005426b84e98d421e9226fc6a11dc9135e00a84c708c21fa220ccca51976064c5cc438f85de1e0a199c2eb06633fdc33c432f8d2638ba127c333049e00541978499071d0cbe26f84d706620cbc23d8ed30fd2119429c84190215139610d85d489970bc46fa44a58162391a199c4df09ca170c127833308c20052199c33106661f1406783db095e1fd2201c00103cd0fae04380dc87731dbc50f43358d463762127c3b90a1d08e618986f683131a3c56b41738d1e0be42bc8fc2826b127c20b4015802a214a00ec2f90af219aa00ac1350472100c40f85ef002a0072012c6930a09007627484d709be139443f81890a76086c62d401589d2135c26f84e510fe207c012801d002a040c0988171030a14ec10d8c2a826b08e42f78331004a00541978173020604c409a84cb072e219a0b9c173080617bc417818909be135c00e801502e20614127833518ba31640c58c54866b135c2748fa70c2505ce11c84030bde05ca127c32f066a17e430083eb110d05ce26b801502e6203c40f882f0312137c012801d030a058410b8ca3189a05dc08182ad107d08e6127888716fa024c27484d709be139443f8239049e221c1798403103e1a4c44685990fae1b6c43884950fea100c40f83050c9e17bc417818918de20fc33c822305462c743dd4239849e221c3288403103e17bc41782e509ca137c26b8015066613a419a880f02e61e2443f821901261a4c44685c3060a16646b68b09199208e425087c3094a123a3c4c24f16fa221a127c7f50bde20bc24b87350f5e1c643d48df10c02093c40782f118de0c6c41f830d1e962232127c5ef105e062412744038bde20bc172818909ca137c26b801509d2100c44687890d261a5c309888710fe180470584970f661afc0a5887319fe203c0b985870ab6363c0e18d1890e71e24201888d0d26221c3fa85ef105e062414f82ad1d7e088c41f47898806223418585ef105e3ba40498321101e0b1417988870fea0c2c27284df09ae13a41568a5f016616c443f46f78b62084a201c4030bde20bc0c486f7110e180470587af0e323ba4127880e8def100c18585ef0d061412340c5791431100e34084d7002a17bc0b8882f05ca062437b8887092e180470587af0f661c6435f824f0296203c05084028def20bc15384d7002a05c427284df09d21944179869d10fe14ec37b8cff19b2058440746f7905e06240128015055a24f4081880f18a229f462d81af03160a1462b468189ae00542f781710ce620bc0c484df003a13a441f8ef704460a84319861b1d7e221c34e853b1aaa34540c58d8a8bdf1e242f782370fea1a0437b901c8f1303fc3fa418983121fd23c1c2a918cd1636177858c8313062442945ef865e0cd430783eb8942105a0c4c1890bde1bdc1f54751854a05dc6a146f78ea2024c34b86f68eef18643a9ce170da51bde44384d7002a13a437b8c6f18f60bc4417861302e2203c30082a71fe11bde44684df003a13a441f86331dee186c15286f71a863e6c0bb881e8ea3221c26f84d7003a00542748137055e0ab44178613107e3bdc0b886010dfe058440782f11d9a2234319861b1b2e06645f846ff999632d40c98ba283130fac2f784df09ae007400a84e905e61a745178cd7103e20fc0c486cf1d9a024c0b8888d0c6604dc0bb861b1a6e32dc0cc8bba8def) (ReplayFast.packedGroup 6 0x843f88087016a180437f48ab82ae056436d880389c2136429d46ff8dfe072c0e38cca8dff2ffc0e28c0884870904121880305de1bfc0ac815710a62e2c0e28867974e064c65c480384860c823edc157161a2afc0e287dc8487056c0ae824305be055c0ac880a84870c64177815909d6055c36d8f1b02ae05641cc86db09c2136429d8ded10e109060268e0f0482090c18c854d89ce13640ac81570db602345ee424385de05640ab809304860ab446688030fb62e2c0ac815b0316087426b8199042e20c45db854d10291f6e41284e102b2056c27581570fb6087410b8831102a083c2d88867106a18cc45548cd81260ab437f885302c213840ac815b09d6055c30088410fb6087410b88731042083c2d888670c662244455c61b1749219e0ac8157032632bc2ec8cb08fb705640ab8b8a8dff1364275861302b2055c1ccc6ff10ce34d40c78bce8487090c26c84e1073214fc22f84c4873305640ab83990f8f135c615439985de1364275861302b2055c3fb86fe848713ac26c82ef0c262034177815902ae20ac43881610dfd09060268e0f05de138426c8013004613ac120831904861f1c309853f1e060e4c04383988f8f013470782ef04820c643e387db1022136427586130c02377a447c1571a251f6e0b087cb82ae345a3e3c2ef06321f1c09b84c510551f1e17787e084871f1c3e584d909d6055c30981610fb63482120c2410f960a9c12142418482090e04984e709b205640ab86db011a336c6a0818b1ad509060ac81570db6024c27384e109b213ac0468f1b0482021c29f42418026008c081824302ae1f8412082451a31090e0ab82430fc122365df818f1a49090e62f8c630486314a443c0130036008405a802890ef056c0ae82f11de600ac16f48739062180444748719056180444147db8fb618043e548678332062c5dc40a585e2004c0ad815700420294779485f8d5638b2429c8030c0220423fbc7e10c021fe22a6c5d9041d11fe3fb855b0ff111de2b284770d1611cc23f8e2d058a153223bc2c1059a38b423b854c907f16c434646f38c1e1bca2b4c8e90c36230a201c5830d450b6e00082db080607942ed8568903f12cc1ad858e901f0424151861f05fe37fa404c0ff1be51e4e19286888c4718a4311836e8eff0d6c7f6424f835e39d41068e0d049e07923bec4b10d320c3434445478a9e2ada139c4b50d09077e2dd85b506dd076e0ed81df05bd09c6139826f1a6d01fe644827119010106042807f004d005604c804100290c962948e2d0a8e0c92295c5470a560dba3b9c49b098504460868111077d18de25b83a50b6a0f7a318c63717ea18c200ac01519391db600a8a6e8e9300547ff403b802a00ea37ac0151fa51bbe00a8fd08cdf00547ea45b9802a16e22dbc0150b6d195e00a8b808b4b00542d24639802a1bba30ec015145515a600a85688b0f00547b14567802a283a28cc0151c79075e00a81d689db00542b342b9802a0ae225fc0151ea5120600a8e9a887f005437a43a1802a39e21c2c0150cdd0c9600a832486df00542764027802a009a02bc03106de015a135c03f00d20e141b382590699022e00a876d007e187202fc749052e0602007ce190da50026007800900be00045788aa30336283202fc00100be28440cb8a0680bf00040cc819d155100260458009001e0b44164831b0efa194432986a700be38a4654425b89fa02320bec00102fa2a8c51d81cb160d07b64078af882ab019c77640b98a4e2c52046c5df0b0d022e0078001156a2c8c0cb8b02801f02e458180b90012195424082d108f21944243800f02aa00fc0458507011a019c12d808f026e12fc20986131c2218e2046c001006700cc55a408b8216055424584811d1a02e40078155011600fc2458479186610ec047808d026e070c1e580d301a1070e23c84871895022e0e1803f0116023c09b8479090212fc1648b7f038a25b4637818b11ea2b720e1c0011569055605c800102aa2ad20bec00102fa10fc55c417d838a070c529408b80020b6c16481e50782100a007c0b900022ad4007808b02ab0664510408b85b60b2400081e5156a05f4019c18b15b9003e05c8b3d16c2000455a81550012122c23c86510ca6042c1bc837714422dd409b803301163fe400780d3149e0f2460e408b8bb61e4a019c2db05a22ac410983a10bb600cc00082db09160b2423c8651079228d2019c1ed05b6120416882d7090e00e4019808b16ba083429987910f16167c77b80c50889022e00a803905ae121c069809919be022a019c6510ca600cc3c941ed80d207b20bec01500720b5c243815904b6019c7938c3301d63d4a019c6570902194432985c3006614ac2c780b100c63aba0aac0b9167a11e424583c7017200045bf81550a22005400082db0592079c32b8655156a2d840e283af0b9a25bc4bd880906d6178c81884ec82ab02e45bf847909160f1c2fc800105b60b240f380b9053e194c55a8b61038a0ebc2e6896f12f625f41bb85e30c9616443cf8df10cf1038e01c808e8173005400480010cae0b6c32a82c901c605642938a4309da15044248ecb09de14042ee81e702aa39940be810b00da02e428c8001155a066450a40b9802a11e424583c70caa195c0ac84ed09de290c1358b6516d62db42f58b69000200140a983270a8a14543ba877f0ee629240cc80b91435))))) (q (q (q (ReplayFast.packedGroup 6 0x213a1e3c48b0fc90ad60ac84e109b214ec34088ab0916139c15a830f0b8619ac1e38d52856b122c355849d09c2136429d8157056a1ad40c9818b0d222e7a35ac15702b232bc24e815909ae1a4609b8e808d03122c348884e8cd7139c27085c302ae062c1e38d10897b05640ab8419031606645d5448b89c213640ac8157091614ec25e84df862e1b6a25ec651091b21dc03f448b85e619440ad815d0fae122c735830d091a3b94444448d861a0c2427384e10b86136427586330a76123430d8de0891b205c2cc8dda8917139c27084d909d63b9443f44838af23bca05ac15902b602d223fc2f90d0111ee185887688b305640ae86150c36186441b884b022a0c3c14e43c790aa20642cc885884e304ac09b844484d324fc33c40b5862602d2068cef3109203420fac2f102b21e241858ef310ee31b4068411b855e046a0e2c02b1de5046e0ae81571515040e25888a8816b16c4107408d886a0f7203fc103016a02341858309061a0b04270801b004613ac0ae81570c6607144098823042e01fc08d82af151501fe0ac807f055e1fea0e2c4eb011a0c3418484e10c66040c05a830b038a0abc0fa87df042e1f720fac61b02b234dc0bb87de838b13ac046830d061213843198103038a07d203fc26904e201fc642427184ee09c469242699ae209c464441f58c360a946b841c5811a13ac186830909c218cc081815902ae186c1528d4303163382081c0b5011a0c240818804831b05640ab8ccf204e35ca081c3090616205c10b830d10860b042708159003613ac0ae81570c6607140c6826304d2040c18b8b8b1b3610ec31d86191076360c22c8838838b0c24275830d09c218cc26c815902ae328c6668ccf062e1b6c65d853f032a18fc5cb83931985063618484eb061a1384319830b102e085c42181590036008c0ab81c5031a07d45c58d731b36363415786191d96046c41c838b0726111a0fac30909c213640ac8157062e1b6c29d86a110750716275830d0612138431984d902b2055c69c8d37062e1b6c692853f033618fc5d483931a59040e160815d02ae098c18b8d98816b0234185830909b213ac0ab8103016a196430981c5100a209440b821702c2332a0e2c08d06160c340fa8835038a204a0fac4d909d602d432c8613011a0c3418484e10c66040c185815703ea1ffc40a81610c36347a0fac4d909d61964309815902ee186c6af40b5811a0c2c184830d016a20d44098843038b208c0ac8157042e05dc0b08ca2816b12ac081808d06160c2417d80b50ffe205440b82e30446058415082490e2a37c46dd8816816b02d4327808d06120bec0e283bb1f2a07d21ddcf9510650716415864f011a0c2417d81c483f7058410b8cce83eb20447fa8840838b20ec7fa880c816b023418487bb016a20cc41286751056137c41840b5811a0c2417d80b5038a1f8c3dd8f38838b023418481c50f7612ac04682fb1b750716420869f1dcd02d6255880d016a20ea0bec59103f607dc0fa8c34820717e40be8003101a05f4046830d06120c2c2fc8003111220ec40d8103105505f6046830b06120c34429817d038a153c1868309078e180441a84ab1b8a0b463dd81ed8f5628020e2c4eb061a0c2427086330616071443982d10ab607b2168c8911066210453888208483088c33541c5861a0c24185824105a20b3c0e283bb10e10f1e300882487771a8425e89fd1ed612bc121c4010775090624c8870816b0b8c05a41c589d61384319817d038a15840f6c0070c0220d430d8824838b1804414417d912220cc420882102070b8c25580b5835224ea046c013004202d423c848b011a0024081817d148202f2081c0b50ca20b2419084e704b60342046c157011a136427580b50ca2184c4298ac1161e05640c58ae8811b02d4164831b02060abc15480b5011a194c3fd408d89d6194c270863309b214ec0ac815703da0234576818b158d023632884e709b205640ad81570bba023410781c5157a2a7456181f50c36205a0e2c15903162bac570861b038a20120f6c4e109b214fc32884e702b2055c55187e9162e3c0c1c5808d03d9040e05a80d1960600ce0ac8157006502d605a80130042006c0ad815d05e60b7c01480bd110e05640ab880b009a0bcc2a786b50d26405c00d8029091a120c27384e102b2056c069820d0b860f7a05ac4d909d6090412187f110020f1c1778319016a184c08180d10a9e17a423f40d189c2136429f8f030726105205ac2430fe20f1c177810309b213ac09b8613082a0f1c17784d90fe20c6412182c710020904270826b026e131426c84eb0c2604dc0958157016a21c437f40b589c23c0c0098021016a034c04380d102150f1e3f882430482153c26c801302b6006c275815d00420b7c244847b091a00a405e83c7119a040c30987db026e11223edc4d909d6184c3fb87da919b004c00d82af0686023a400c7f110020abc3ee48018fe2090c26c81590026056c00d84eb02ba233416f8029110e184c069820d1002214c5868ae703e629aa081c013004604c408148cd863213640ac84eb02ae184c4298d991ac2062c69047f189c213643f888d1119a14ea468c15902ae1b6a466cded10191fc6121831b05de09040ac815b09d6055c36d80931e3622ac6f685dd041e1fc4419882102c2085c1538cba8fe320ac0ab81590db6138426c853f0026) (q (ReplayFast.packedGroup 6 0x11ac2348619084912fe037878c891b12743384121824230ca245c191175d004e00987dc849f004c127445980261ee20e2c01303890936009824c83bb004c0ee401580260052020c0130081044600981108833004c29541df8026077a1dfc0130c450c9600983248117004c04543bb80261e3a1d0c013077d0e1600987488077004c01d436f802640ba15cc0130de90ad600982b484ef004c337425b802616e210fc0130b6d075e0098656831b004c2d2415d802618720adc0130b0d0566009856682af004c42e411b80261462068c01303ad02de00984ec8157004c15c40a5802612fa03fc013074100ce0098384804f004c1b740218026009a00dcec507b5004e00d80d100261f9200dc15902ae1b6c009801b09c2136429d80210bba3a7418587e4804305640ab86db0036138426c853b0bbe004c0ad807f00660a9c3f080210fc901fe05b8277037201fa019c41902b2055c36d84e109b214fc1c88369003614ec2ee85df197635ac6b38d6d0fb23592010c6df00fd004e0ac815700261b6c00d84e709b20084052803300fe087c77980b10236177c2c24033806602940ab801302ba2a2a052c02102b2055c00986db0036139c27084d905820b2424680a505ea0bdc403825b0a7e021c2a6818d0fed029616082c9091a00ce413802102b2055c00986db09c2136429f8087054e1062010c15902ae004c36d84e109b200843e680a50a75008603f87cc8027004c06887cc8027055c27084d9006602ac29f808702b6006c42486df0026008406f80bd031b03fc231818c84ef116440c40ab81a202ac42a8277043a02da13bc0d100660aac1dd801b106e02ac42a848b10320c4c0ac815b041e19f40ab8c2b1a5e362c0958277190d122e0ac83bc8157034401982ab077602ac00d4459842e02da1ddc83709c213ac42c86330c36362c1dd8159031635521ddc1571a2900ce0ab815901a20eec00d80b7043a215410b881908b22254019882702c2136427582b1061e383c332888f0ff61fc222cc0d100361774158830f1d39034600d84e100fe0bc406884588777136427583bb0c2613840ac815710ae122c29f87fb0732021c3e6448b8776215c26c84eb0c261fec6c4445980360c5c24643bb82ae0eec401811b0916201c70f88268777006c34e869b109d063654084851c7102ae34a884e8037006c27084d90cd5006e00d83bb00fe1f3405584e109b2170c29f80870fc902ae0ac815717160564055818b016b06645de40ab82b2055c433402383262e9a00dc02300fe06e405b801a804705640ab801b004602ac0c88197197102ae0ac815719c6062c6a240238036008c27084d9016e170c10b853b016a2062011c29f0036138426c80b70b86085c29f885710b220643f284590da61eec3de87ab078a3db432288470bf229943fd401b82b2055c5c5818d0b8634e466784e109b2006c011853f1e060da41c9838b1aee360c6bd84fb00c2147c39b81e301560d5c7788c8b0836366c0958f1e84030c1410047fb8c02209a3fcc0c11e85087e0ad8157043e01fa3fbc8570ac2211a3f8c85702f2213a37bc6f71a2d1fa607684128fc716bc56747df9bde402a25ec4651d0110660ac8157083212f444647cf98ca1f3a3eec5191c7d1f6e25186708d0b3cf44ec8684867f055c01381b509020cfc0c246ff845e22e203ac0750dfd1f661d78c710b8e2ff23ebc4af1ca11f2e1fb8e508f930ab431a41218022003409047b9828a12fc69543cf982e0f3a3c9c0ed0295093e18781af041a05fc32882f9049e12fc0a28fa0849f0be4328830f035e34ac72e824e83b700040ed46f388ae1bca19cc37706711bfe0008c1888ef1a3c23b46ef862620fa348c3090f7105561c981548c13128c80845d989fe3af226fc4ab1a75120e0008aa288f70c3c7f943d785fa291216dc4b31f7d0ad618886ee845b08b43044255800209520eec259185a051c0a28365077e009c1a581dc849b12d43118688838b0bcc18681c483eb0fd422a877e838b1a4c3c9878282fb1a3c56440b78d2202dc08dc3bb02f902de05b869102b2056c0e2811b05820bc479a881882373bcc2a7811b103202d43f2885710b2280422c800e8237004c011811b1bb20c2c16d847a82371f7c779854f009a1bfc411882118de046c40b8f291029071605b8691038a09343e681f50f9107160ac815b05820bc440c820d019e1f320bec2f9038a05f205bc691016e0ad442743bb85f2120a168c0b115e50ad634882b5016e131423087e4856b02dc0ad81570fca213c15a83d70d2a216442b84ab05a21eec3d58a011c16153c36f882685a30c1433b8b291b8a1854425883709663b5a15ac21b10a905f60ad815d056a1b5205bc2f11de6153c02687cb016e177c0ac815b02ba055c01984df05bd02de0ab815b05e23bcc0f287cb0af215ec05b854f009a1bfc049832105f60c241dd82d1061205f44218b2910761f8c467883882fb05640ab81770b8632e42ec819902fa034c5de43bb9122210425587f911060abc80683ba8f970bc4245824d04361f620bec17d189207cc6ae46ff82b60574329830d05bd1b563288fd88d6b0c4c16f469180fe201a126c4e709b2056c0ab81e5049a3bca340c2230d710ad627084d9056a19ae29d85c382b21f2c1e3cd8d0316355a15ac8ab10060ad41e3815902ae30ac09b848b0daa) (ReplayFast.packedGroup 6 0x20764ba87ae90370bb47fd401d8d3a0bcc00e857903d63c140f34819854a129a40bc29f04fd10466328cf308212056182864f1fe9204e0c68534902305840e6480d8c2210522bac57514a91f566a581911b3d1f362ac855d11f514d629a85e688ab0e7c3ea401588aa0052090c12b0241106677084188f9717343e647b98d1e1ee2273c30909cd195632a87ca8dbf0be436f407591b601d212accff035e0c2c69582f104a90eee17a83ba900f0be42bc8670900b0bdc055866c83e707cc6a243f387e614da401c0a501b5200630d891c88333acc20c47fb8ff600123bdccc10ef6079a3ffc1931aad1ff62f385e507ba13f41ad83630a7d1dfe337877e890312040f247fb973a35f23ecc2f10fb2079a3fbc4b50cfa112a201c57b08051fce08d814284ab09540f247f18ca2128463943ed8ca60fb22dfc3f50b7d1fb62398ee28fcf0b4c07584808fcb12d457f47e187360e5c280840c8fbb0fec3ba454389aa150a194c4b306511bfe08b86fe89b313646c047d9859a0c823e2cf9103d51da63b48cad033a1f12245c48b17851f562b78a808913134460d44878912121a3e7c7cf1af90d5618581af05e2388c2fa83550b091f3e6e487cd8b92372a038ccd51a1e3cf40c089d900e11f160c88bb08beb07ac28481e4890f121c2fa82de8f730edc1df80270b5209ca3bfc45d0efd1bce25086f28f1f11d451443a589420e941d3807f0236104a2b6c671046215b23bcc1451bf91dd61cf83d90d96077a35ac653035e1ad23b4cbd91a7a064c6b3404783d607a402384808eb708cc45c47598232045c010474f88ea31d22c0c3f51fd915be2c0856f004d1d261828bc68deb0d24811466f822619ba36fc5791c191b66089844300d204ea1ebc61b07ad1ade1528b2e8d373cf44ec87c48d172d14424466f821e0082335c2a71a1102d605a8cb88cd312ac7f3415982b217921aec35d202515b62bf856d004d19962fe84148c4b135471a45fd99ee3c222dcc7571d821de213ac69704e9169654083668b470a9c32545878ab2156c4bb454d8caa39722a5c0eb004107160e285fc81e307140784537838a1da2295c1c51cad133e0e284ce8a2707143ac4491838a1dd223bc4011ca111c634c902a88d3088c597416d8a261972081c8c711ba11a46fa8e730efa00cc265869905de14a447088ad012622ec44f82ad14ae392430080b302c205b446f8ccb0206085c459446991c62374234869f203e024c184830b09562304459889f055e3f9c45d446991c6238424b82ed113e11a445d82ef19ea384415788c1059622fc7a5446991ba382c3d48df10dc63ca433c88c10b220c2463782ad05860b146f68cef11be03044a0821311650cbe186832e885f05ac68587ce865b0c44316861c865712d41fa84a10ca219a4716860b05820b1c126854b0d150c9e29b85e884bb128403f8668838b11a4428846904ba125c44281c511161fcc21784ab064e207424886f3105a0bcc7f38c6f10790c9e234825d092e221424a886f0ca210bc2e1852a84bb11a412e883d06560cb40e2888b0956193c193425d86560cb423481c511161fcc21784ab0c9e1ccc3e084710f52115c156825d01fe20b4705888505e63a6466b881d0d3a281443e442f8a5611dc23488750fe6071444585b9085e1134227810510ca021c0a082ad0a9a20f223bc46910ea07144458497110a161c23b883c8b0f11a41798c6f0fe514ae23487d488ef0c04084852a88e311a40e2858711150c9e30d8733165507162348327110a12dc0e2885088d70c44312868c884f0fec53a43b78b4611da194c4570b490c9e234885108d21fcc234832710ea1f541db883d09520ab424b864d08d20cb419584710f520ca408284270c2a11ac226844f0282021c4324427892e11a43b7873510590ca624b832b065a193423887a905da0ca4213863b0cb90ede30f84a902120ca624b864d065a0ca41958fe2864f11a4568887d061a1fcc1938e1110590c9e25a84970ca611a4193832b1c161ec43a78fa508ae20f42d28223054621bc1db8ebe8b4b127c2d2461d896e18722c3c32d0656193c2c3401587ea207c1cf8e39002a39f2192c67d0649195e1b28fec8c47026409d8aab0072008230ec6890d1a16bc35645c3819e07720e2c4a10389129e0bb827e88d311a424c89370fcd11a62348e7b09323a0423087fc88d70cb4194846a88d3170c253861d06521e6c422844f08d1129e2e183290cca1e6c2e184a70cae216c3358868894f129c327832d0656125c311466b8d3e40aa332c44f08d216e22e1ce290cae21ac2a48e290b85195e71484950cae12642e18e808caf193c196832b094e188e39787bb20151876714879b108a213422785b8885f193c196832b094e1adc21745df889e042a2e1c4610fd916e6327832d06520cac25386190db116de24e869f0981109e1968329084d16961cf8c7307ea051c0a285a502260d9479245a5823600841a5841088d711ac63e4587895611c22b3c50b0cd11536327832d0656129c6f186cc876f15640a483b68a57129c1258d1b085d146611482ab10c5109e235875b084d144e2fc865f0a9e29a2217c32d0652186421744fb8962162a276c08701ad13ae2ac8a0088d311a471387bd2015139e1778e8e84d714bc13544e1896e2bea26cc5131a0d07660ec825488d70cac196872e88d3))) (q (q (ReplayFast.packedGroup 6 0x7400d80f91cf6252a07ccf9509a612bc07c8e7b12ba23f43e680a305da1d5c3d887071eea243406780dd01b6209400b801f013a04741ed8ca913a903e67ca8e7b12bd006e44c801d1c52006a023c1650041006e00e8047003501ce287824a808f24b40bc84a912660bb4495849500e624d418387df049618642fc86010f761ef448786dd0f56389c7b68a0111de153c0238e0702ce12642578e810b16113408383f1090a0fdc212818d0fa5011e17a80ed01f2052c05080df0f42011a083c4171982381a039c6951dbe3d242d78123189e3aa42f380cd1ccd006e00e80730035035e8058619089e1ef41e2864280e7226449880d71256124c2ac82ed020e24d4255833114023fec2c887b312021afc06780db01ba39d431e83dd0422339405080ad014e0b2c03485330712052c010807301da03aa083c0d71256156450087b10d7a3d5c48084fb0216086c3b840d7925624cc1368935093a3a0406b8901019e093c22f891d1002042c1f28e29125a006431a81091921035e24e8e81089a09b449a82f912821ef41e280d70a9e12342fc86430c3238a449640d7926a25043df86bd0b323a040ea808d87ca173a00dc899125624c400e801b020e240447782eb0cb21f3424980cf011a313c2c885c1066224d2046c0cf095e3a0471b86a5011a03942e083dd0a5e2e6c06b80170b160d9a083c1071262124c32c87cd0b320ccc477410783de24c432c87cd11de24d42588f6d039e1ec200dc92b113224cc498801d020e2404477855d003a127432884af1d02033c22f804d01b6209400b809d1326006c1ef41d588be042a083c92b03aa041c49941ef92620864477410783de151c4778931095e12ac2e983e5020d07be49881ef0aba23ba0f7c8ef095624c448782e301461c320eac93504da24ca0e7c6bd0ee2041e2c5810a803b007445040ef84463d040fb8e7e803b24bc077801d039e13cc4ac8945092607541f98923054a124c7a587bb0f561cd448a87bf0e221ef4391861b060e12ac32687ef03de05dc25386b710ce04140a68109020e0af415b82270406197c2c8859d0b36157c289822b00e21cb4494872f014a0eac1d68c0287e7208c48341fd854a05dc25386b7029a07f20eac4f312b20bc41848cf50636245414f82e70c021cd43ef87a90f5e25343718df1078a1b4c33c86150b2212cc494864b089a39a4082811709be030440141cf928a24bc07788f705d615841f989150c02073c4b087af0f621c6438382a702c206ec05181d487e70bbc67a8ecd10ca248a0e7c60112c21ebc38c82eb039e0af41d9c2a71ee107fe18486970b62204c14041cf92c21ec438382eb0ac2073a00ec92f01de255c34e868301260b3400e895711ee24bc0778a2f120e085c49780ef11ee217449780ef065e256434183091246186c5178907035212ac327869d05f62514171881504461eec394867b0e0216442f2854f192d03be450892f066a25140778cff053e3ba40d7830b12aa3d5c06789591d5613c4183859102ea19e43dd87bd0f561c8c1e284eb12ae093c49188670c3609fc32484b304f60414226822110b2215436a40ef920e25544a2847b12b212ac077881b12ad03be483847b12b225542cc89410f7e1af4272894512aa241c23d8959125e25043df86bd0f761b743e08335092a12ac2cc864f06060bc410d85d10a9e155c2a983b307561ccc1eb892319ea245417281ff01de052a1ebc7bf0e221ef439183d683ff086c3df87110f7a0f142cc87ef054e128433888570bf2069c32281ff0a3a186430b83f288f724bc19a8955128a3fac34989570ab213ac3d886bd0bae255410d894512aa0f9419a892f1fd61a4c4ab84eb0f621af43d783c50f521c7c2ac82f1061a0c6c14f84b70fde17442c885970b2a1a3430a86450c9218042ff85fb122a14ac67a87631246114408484a6866b228447b894505d2125441389590f0624bc18589550aba033c23d89570662164419a821288f71e0c067892f0f060bcc328882712aa251447b855d009a0c2c06d8825002e026c23d8b90904f1e0c497830b0b82033c413478391ee255448389450aba24bc17480a31eea1c043838df10e161ec43c1894112b11e0e1818955043206a425b875712ae1a4c4f087830a0a0aa42c88c43124521ae30c890490d318644a848679246253453d8fb490cb3f344ac485d96f2245242dc2e512750d7e06585c106bd1f863f08b3e90b3110c22383fb1d4630ba42bc2f90ce22adc784485588b200340d782cf08b2236c48f4853873a14941cb48518146224a046c5c101ca3a04067808c909f3864275484d9d2a198215ac6050c160ad2425c4a11df1211e10b8cb29027376404982c50516083a2b2c2f309423cdc33685710aca1814409807e908b0b347e7484383ce3dbc338484184620ad241cc1b5107111ee184847b0111074610e81d0866b0b1419a483f812a037241dc0cd107501d606785b307ba309403a8210907b058410e855b198d073e0b081ce86571284303832a8beb0b14716421f8bea087a41dc07d01b920e61878e8e8a6b16b429a4837819e301a41ac9130b1206dc1074833818e032c0104831819e16cc603482d819e093a13ac4b504e920ae06785b30ff920a62d9882786c2209606d80dd007202f2411c30b104306bc4b945f5814a17d22ebc21b0bad198617e81770cc1) (ReplayFast.packedGroup 6 0x12dc25186510b6a0f5413682c7091e19541fc83a10ee906ce10e81b2863f26840bb89c681af128c17b89d30d560c7c336854f0ad617e413488050b22033c1cf8a1d16c6273406b89c88663093c055432b88c629a2194c32913990c966b48cdd197506c60d88200863f0bdc42f42b7889e19220aec68d02ba0f6214ec2b7053a0ae608880da836303040d8427389563eca0efc0c9019a00841d0834b079106c625987390b1e10641b282b48097182c37a404985ee12d42518651073e01643bc80c9019a0e84010878107921b2c024856b009606c41df82730d1a198c7534059896a128c328839f1e2a163c3bc863706ca0e841e586cb03be0efc1fd805907d90576315815d0b490ade30484b709463c5431b85bb064a077c03f8fc50ca9093e25b80cf049d0a7616382c30622128c1cf84b707b63c5431b865b053a057433e836f0ace3daa03cc36900f109b6251826c82bb15ac2be815c856b0e843c0426d864a182415a8840849f170478a424d8e260a72113c0871519067e38b86af034e067a112c6190c8e2ca2101c6151ea907de51f8ec3154d074608d813a839f3bf431a8b10838b0edc34781cf0f7209341df860519a5048e2378af6815702ac4e540f181e2133c0e28225049102ae055812313a2273c1768a270f5237c42ac849309560cc47fd8591131a033c0fb8e75061e07420fbc0ab139e048c4e886730ab21aa44b684d3043a364a0e8cf4b137105960668020824702ac09181d102c907b60d78e0d03ca3dec06a41d189560be433986ab105a26e41528f7282cb263409182f9139e086c2cc86730d563fa4134412382ca273c4b6855d0ce61aac04680cf03da074409141ed8aba087413485910e021c0c6f8879520161dc455289cc82cb19cc4b689cf131a16640b241b382c233220b2c9cf043a1aac4308eb11b29058e2cc80c387ae19d2055c9cf018627442ac801b015606e44e98f57036626344dc8177096e1ab40b286850562356c6ab823709fa3cb40b141b38622273c7ab898d043627442ac86ad152216442e881ed0f29030e00d80ab13a63d5c0d980c302ca2adc158416593720a944c68177040613440c181f71a7e295c2a0850102c907be3db880e8187006c05589d31eae26340d989b90372273c2bf821b054a07bc101822702c6093c03880c282c70a944e7821b0a82058c061c0c31399093e7ab89cf077a2632113c9cf131a086c0bb87411e5a34ba101c9b9054a26340bb820303ee01c44d689cd0c3e369a0fbc2a51a8634fc30f81f70a81080e4ec8f2d1a7d07be4dc82a5139e3d5c4c6821b0afe08dc1588b43135a35a2055c9d30156134c359896d131a273c10c855d0d5a364a055c9d303de273c4b680ab011a12dc2e080e50c2a080c4d482270de62732113c41b09c6295c2c48ab68407033c24a855d040502ae18989cf12da157432984b7019e1704072859308d61854315804d011a125410189a905ee0aac11486311ca618e40da80ab17b63a945398c1084070ba40e882a70e0a1c241e286bf0c9219140a5844d0bf203b47ef83de83df274c0f789b912da273c4c682190aba02341748f750e021c0c385871f0f2a0bf44e781fd0ee2185430f89c903ef058c4e641ef92da273c4c682190aba0c4418184b7011a12541748f750e021c1438487030dc60f1435f879502961dc42e880ed1392164404387e50d1a037c06e89cd0c2a030404c84a9017a054400881050c4604e4226829f0c91075e231814283ab01ec010419f85f2210a0b1c08708ba0d6c79587e0818705dc084861f094e1c94393871f0dfa1ba43cf819f034628f43248645005e030c22784f902c61bac03c41b386220be40d98a910b7616d41c241b3836616ec2da867d05f2128415a856c836712dc18882f90d1a0ae4250867103660ad207ac0f501f600820e7c45707ea0caa0d8c5b503ae077c1df842682f306c47a8416588ba021c5774123817e26a2046c0a312d9007632584210c89006e00e801b000e38a4274889d11463e5404688a50206213c805411d8c020b9c3ef408d8932229c4528e73061a12c43be86990ab216442608615089a117c08e810b05e2023418f8797053e265208ec4d30176214460a41078b320f5a003c01b000e13a400e40f9893a1a7c2614007800e38a400e40078036007407c80071f2a12bc083894312920c1c30c824b05da125c3de87df1d760f14300844d122233d432482a51241041e08e8f95020e253c4ad8909060e1864125849305da1ef43ef87230c02245c67a89250212206208ecf95095e033c1aa84f101ba02b4033858b011d041e7ca84af023a048c2c5810b07ca041a091c559092616441768330823b2544485900b0b321efc35e858b02160f942724107824612ac08e8106824719cc67a86350a82372c6e6859910d50476255849305da3fec47f86010fbd041e40d8904800f03e400d801d1f2a001c4a3894311e6252480587bb0f561d5a003c01d00363e5425780f9000e162c08584d3020e253c2c383e51f31041e183900b00e61eec47c87ab09d5001e269867310d2256c4a888fb0f9a028c80580070f7618d43818cf503a2246207cc01b003a03e4265895d12960bc44a984af1f2a257c27587a90f5e1c7c1e2858b1d76042c22683e5020e246c67a8019124e18d4084861f1921041e300880f0c96249c14f8f9681f3)) (q (ReplayFast.packedGroup 6 0x3f1c38a871d0e3e1afc407827d0296266c08280ed08ae04ec2df8087010239da03fc69d03f6262a025c2e3138e268418f82230352058410b8aa10e55005e03f8fcb009200944dc82ff0446005c2bb817d13a612ac30d86770d721ef44e6872308ae0fd4068827b009605d415881d30db605843d38ce0802f01fc4dc822300923f2c17184a1004a272c051817f0562058400b81b313a612ac30d81bf0c6a115c1fa841119b632ec0de893a837f33847618c0a8367128434785f50365005e15880250092272c05189b905fe3f2c25086510a9e3e340268aa717f22fdc0d381b313a6186c670863508ae0fd400b80c7013a307c247814d087a31aa0d9c1c504721fe44e6417f9396028c03f89b904463f2c171898d03520ac40b08177042e07dc395417d8aee1a3c1db817d04ba0b042d486870a46178203fc1b309420124012898d061e06fc2bb8e3b0222072415a80cb02fe084410685a70b5a0b1403f8d0483a7235c80441bf836606fc4c64017802e02f408d8aae839b031c1b041bf861e00940678828836700940c489d3042e009402481bf03520b8c0b08e3b014207340d98700839308bc07b8c22837f272c10b80a303520b8c0d98701102106ce6f8815c82f7185430c8f551399057680586d304062732078c2170352028c17481d302f61c0206bc6af0e421ada038cd3913b2366a024c025125e405c00d40258092035c4e1802513ee273c07880710c363e6c4ce8981042e0574369417b8e161c7c0fe415d938627dc30d899d060a1ef43df87230e2207f2078c049136600944fb89811f1e035c4e182230602186c15382e310f212ac369893b0f761ef40d681ab0e2e1c8c124824704fa09ec301805d80ba05ec07840d78092273c03882f318dd01c60248954804b01244e78693017e012401289ce809306cc0248071065e035c4c282f302ba31bc4b583010c363e6c4b382231d320a7c1858651019e073c25586b90da6282c4bf87bd0bf21c8c13e827b0942170c1fa8457029a05d40c586710c0e20d461441b3809201c419780d7130a0bcc0ae8c6f12d60c0430d8f9b12ce088c74c829f0616194406784ab0d721b4c505897f0f7a17e4391827d04f612842e183f508ae05340ba86710c0e20d461b41b18a46212206bc0d70b22012403882f302ba31bc41b40d78362012403882f31d320a7c197815d18de3e6c06781cf0366035c0a7c3eb0a81035e10e893d198a361461b89a5039215740df814f01ae282c2fc87da8367087413641b1809201c419782f302ba31bc7cd81b30b2226dc4e3822302c20b8c10e830b019e06c40e782130a9e3f7455081a71f2506ce4db81b3036326dc0b0821d019e073c49e8cc70a8215740d889ec839f3b0c3ce80d483673e340d98c6d127901c6024815d00e2058e15782f30da20c6a061c9c716860a9456d407182ba012406182ad065e0c94024832f02ba030c156829f05e601c44c389a105c605848078163062e311a0b1c98b0c360ca44c3407180920cbc0ae80c3055a086403889a502c626da038c2e30092057406182ad065e06a410c829f0572088c0bb872b039e01c456542b98092057406182ad065e06a40b082e30432271c2cc8941057209a43dd84a3073e153c3818f9d0795030e0ae804905e6278463780c3064b258c4c2821b0665030e0618987040205848078324818708641a58599066a030c4d24355854e0c921a5c9b7066b0a9c0b083248667258c0b1896a8653088c2558a0b0da61ae449d85f90f76266c0d38717090e115c25087e9048d0ae60d482e901ae157405184ab0e19035e06b89ae83af021c0eb429d89461e02136c54f04d108064c382a3131505760ae804905e6080474c832f19ea0a7c47b8959066a128c10e8923060e12ac30d8a0b0cee17e43df8fa90d7a153c2e88591106d0806024820111ee0cbc4ac821d120e058c491420182ba08040244241855208a45ed853b135a148c3484201855208a4425415d91ee01240ae8335122a128c1798f7702c224f42a081b1819e207c41f415d91ee012419a84a305e63ddc48a832f12b2241c10e8161127a1664091ceb11991035e4f689bf00b312ac49d404980920164055896d049e087406b4049824626e44c68059125e02ac0ae85910b32274c25b8049073e0f7c4e683d9018212a4084861f069e28f43738e2715be10b422789c882bb048c4dc896d131a086402c80ab094605dc330870f0df60a940d1807701ba343c6998d2f081a31b43068fa8824724bc57180598246274c02c89a9015605741838591019e1ce431e89cd0c32092c15387bd078a0adc3228649139217e42268e4e82bb24bc0ae89cd02461aac4d480ab094625b41fa84570822401a0aec12313a626a44b68619043a1aac33c87bd078a02ac25182a704d23eac3224123866201664b6898d13520ba402c89d30956048c12089b88247263402c89d30b3212ac4b681a9043202ac2518651073e048c25987790361048e49780ab131a01644e9896d035208644e685990956186435582010182053415c8ca10e7a327a02cc98d12da24bc0558059135226e432884b71f960ca41118303095204247a1861f101e030439087270b1e3f6c3af812280b324bc055815d022a339c3f284b5094619441cf80590ef203341ea83a10fba1fda0aec92f062202ac25b839f053a03340ae80cd073e) (ReplayFast.packedGroup 6 0xbe20eec015028a0b740ef81dc808f0bd41558239047a08a44d38b8f008d0e8e3568ce686bb0e7c32a835d08a90e767058dab0f510be67db82cd05f10e264268385854211a2197c2e3065d012e02580cf0b660f741f5879080cb019406e41d3827a050403d811a802300440e9431f81da0c7a1adc0a101bd0046008835a86df0f547c041d188c607421b0c1af0b66033c4b9830f180d0596053816486b70ff43bf4189831220ec052426d844609b211ec2ab04790ad624f82b482470bac091424185de09020f8c2fd03e107ee24f81fa8203184408041ed819a07b20bcc2f118dd029e053817885f30be47e740c7810e118c1a180c6869707241a2c1df03e90d0646b85731f1a3b0c1e6433386663a6219ac161054e338a199c2c5019e3752197c1a9042e0bda194c2e302c23df2193c32d0d4d0c961538248863f117409d430588c6050217bc22305423e22168c269039304340e442bb8c7a106472642b982c233c215bc3410a6d0a761fa8457074a1fc2149c3f908910a3e0d4816284db0a8473f40fb81fe075a042c0fb010a050a134c09f03ea032c12ec3a11ec2008212dc0c11479019e06880671d1107ee0a283f903f5095617b82af0d3a3c32109c8f504263bda11ec229171e03d411cc1471071031e429839d0a7613fc27e8a68813f06d406383a30152027a109c531088d05a61e38d16820304040b48c2684230dcc6df415997d61ffc6c640b78a6a02dc193815884030e4c2a041fd948e353a0efc49f073e077a0fdc653096e0f820fbc54f1cb507d606e80db00f60e820eac08103a907c60d482171f0d074e22e835b010e207c1cb80cd0192074a0f6c4b3113507ae058818883a70d1401041c588ae06fe75c8dfa837b127c7de41b389ba3cca0d2c39f1501067e36d879d16e501c60bb8070802b0964004801503e905fe1d080da82fb02c42bd83cf05a105ee49189590c4225320b9c4570fe5058e24b864d05c6028c0918f6d0f521ecc39486bf1f09057611182fd1fb61322091c56101463a147b640f18d2e16c480a831301263b341628f3b051e083a06bc0810262152a061c6a30a0902ae43d86550add01d60868fb880cf0044006812480bf017c1494025931a086c4e74017819e096c1084007802e019c2bc8173002e019c17c8007004a1a7405f88450641009600b80671e16005c0338579004a11fc36f804300e9009600b80670af2009432780ab0e9205fc0d3898d135226e4172861b0446035a055c01700ce128440385f9000e00944d482a702f6379c0ae407f896619bc2254067802e01fc055800700ce024c157850480cf02ac0038163002e0be4055800718de030c0d7830b019e13c45c8806701b9030e055801701e202b405082f9000e31bc01280c302fa02ac00b82f9000e31bc0918024820f19d410d81068247005c25581231316261c42d81a702ff128442b4123860e16644a087bb0f7e1af410d83d70dba1664339864f002e0be44d289bf092a0b9415384e502960f94250874d137619c40cf808718f208f40918c2a8187005c17c8c6f0cce198c0be854f0142030c4cb898b130e080424a84ab060e186c17282230cee1ae43dd899b0dba1e4c70040f1802e0be40d280ab000e03c400b8a5d03d20be40f5818901be0be4040807b064604ac21d867108ea1f9a078c54f0cce198c00b82f90156001c637802501e205f64ce89c30cd226ca078c0070156009400b818905f231bc061898b0402261c25583070c360b9449d82230cee069c35c87bb03ca1dec4cd871702be3f2471940c38b32086c13440ab804a19cc00b82bb015500960128017018603c47d389d2818705f400380ab065e27dc0bf8f9b018505fe00b832f02fe02b405389c705f226dc25081bd0ce2271c0d9866f08ae0fd42598fed1db60d8c7d841bd802e0cbc4db84a1015a029c2828663036619bc22b83f51c02195c08d41b38546088c77e89f3101e3d0c38f80c10f3e0adc1f589de82ff005c19789f7138e0be40d989b702fe0b9411182a31c4607a40f589a1194e069c18f821b15961caa0d9c32f04aa030e15789a10436030a0d2c0cf03d905fe19789c702fe005c69585050cce198c0c4845707ea34043f84189810e037a0bfc9b70546088c77e89f3101e3d0c38f80c109da1e7c15b89de82fb005c00382f918de274c0c480aa82e702c414e40f182e6005a03fc0b10b060a72012c4a3002e02c42c18780802f009400b8abb002e00945bc807f12d902fe34e86ce80ff005c03f8b79004901fe03f80bf002d01fe0be898d00fe26e449780f113a6186c17f84ab0cee1f0437487bd0e46009400b86f3156e27342ed8109147a030410880db02ea205c76c417d80fe26e407889d30c361b4c3df87110f7a1c8c17f821703f903c600b8ac5004901fe03f800681a33ae409c407f95c6005a025c5b30bdd01266fb8660802f0124012801712ce012c34e82f301261a0c6ec832f18de0a7c17d8963130a25ac0bb864f0956088c30d827b0e461ef433d85910e9a17942f385710aca1e9c1728d3703e2035a025c96d002f012401284a1002e012c34e82f3202e1a0c6ec832f1e6e31bc4d782fb130e26dc2a789a50c3603c2025c9a9002f12840248025002e1a741798093202e1a0c6ec832f1e6e31bc7bb866d053e0bec2fc804b00fe088c171861b034a265c24a80a302c2)))) (q (q (ReplayFast.packedGroup 6 0x234c45140d9843a25b2066c6a3076902b64c18007115d025e24c84bc80db1d5c4734041895e162c2a4839f1cb62984004824280531344721400d812e0ab400682d9061601041078a5f00da23d41e1852700520114066810a8083025c15682af001a08241ea810b008215040668b01182e2252020c00d012e0c2c1638321055a08241ea810b055e177406680410159033606c8137077102b63c28c170771025e1638e988083018c0ab400d858e0c2c18d80cf055e05140a38041001a0084036880b1f06279450f400d809a153c16c82c7001a00a404b8a02815706a415f40a783f6077c3f1407f800e1ab2021c5010a0e17a201dc0ab01ee00ec0ae8361008500ee07d82f5007603dc055801700fe029c06e80df019e033405680a501ea1db409c8261021a33043a689c90ed22dcc1c0836b0f1a26441bc848a81f7005c07d403b8156005c003808700761ab42a080091b520b746c680250776043e15289b8807701fc043807b014e02ac07b804b02ba00ec17a801701021db41308cc11b9e07540e4822b045a0fe4525812d031a097c7548c4f1952034c4e489cb021e056c3ea8d7c821f36746a381911ae903de00b80a70116005c05381130cde02040b940ab814e02ac07b81130cde043c1df40f7814e02ac00b808a81570bc400b831b061a0b2c74c817900fe029c5af86350e9a001c05582a50ea235c46a1899f132e26844cd8193092a0bb47948bdf0fbe261c043807b00763bd2055c9c5138e270424b82ed023a1f7c77d89a4802f02ac009801701ee05e41578ad10f921d345af8007025e27144d289c70eee2702097c007025e27c44d88f2913e504be00382731fba0424097899f079a2682097c29f02ee129c641872702561ba417080dc81ef005c055815d05560a7c07b898d1372273417e81090952187c25387270dd2054406083ea81ef076c009814f0b5e12dc00b80ab02ba0aac3a6807f014e001c0f580ad062a03340b2825101ea04bc07b81e11856135c0e8431583b60372128c1eb015a076c009814f0b5e12dc00b80ab02ba0aac3a6807f014e001c066816501ea0944097c4bf1d520f642428bad025e3f82128c0f7078207840858539176a0de46a341eb81be076e00b80ab02ba029c0ea812b045507664c681771371074e606814918c1056e1bb83b1181d053e00b801301560574155874d000e0c543538b5f0c6a358c5c98d9b0326062c5f98d23010e09440ec81db07c1005e1b080138156005c021800700261d040ae81790a0a3cf40a74043800e3d5c3518505139a0f5c4d4877713a5004e00b80ab00fe029c003804302ba004c178808700f602040ea843b025604dc0ad83f90fcd056e2fe877b0829010e0d780cf09e2083418782b0802702ac00b801302ba056c02141718f961f3c2e58dd68087074c0b8804301bd056e0098017015601fc00381790a0a295c3518317096e1a340ad81d3182e142408581eb179235d41bc8d7c83d707ac5da8be9156608cc10d8b32846726742ac899683d7064c6a383791a95074e61584d7195e07460c98b9e82b70dbc1f54013802e02ac053854102b6140427f815d02f220ec2318415002607420adc0170156001c2068f2d02ba14140a7c6a3096e095a00bc0ab000e0aac15786ad03a6005c0ac8b25029e033c0128b8b1b36059c0ad8b5e802f074c15780070d5a029c04381d5025615045d681691b1a0ffc0b380170049074e15782ab0156029c47a81d303aa04ac5258b15175a033c29683e283a7074c2938a5901b9074e00386ad0e9a3d5c5af86351bc1056e2068a5081ef178c75085e8815702ac089812b021e0eb2055c0ab014e115c09d80f706ca046a07bc4570b0102ae259807f014e001c043807b0102075421d813709ee0ff445c86ff0fce3fb422282c304660d8c3bd866502b61f1428685e28117115c0e9407f814e0fcc0f590290796020403f84d502e207541ff807b0466035c26e84d50a7a072477b86da80ff02c403f856f153602aa03fc0a707960754040807b07e602c400384d102e201fc72280f707f20fdc045861308250fde1618b3680ff0f2c04083f309a205c403d81eb01620e7c053847500fe0fdc3c8801702ba0bc40f282d3059a0c6c06bc12b01ad0fde053839f0796020423a807f08e602c41f984d102e207a4814858f2026033c0ae84030a0901fe1b1807f0a522cea055c0b11a5602aa1f9c0b101be029c0ea84f70162036c43d9029010e033c0e481fb080615045af86350d9e00946c543ed80f606121f2c9171d0626ca1ebc3d713a2118449943e18aea17942f485ab0a7d0f5e26389d087a318a42de43cf8a0614ea1e6cf29130d06261e8843282bb0f240c4896d131a001c4e8864d139a26a41e689b91f9605721e6c98d079206244b681a90606001c4e889a902c60d2c4e54189800e27444d489cd031226e44078e150e4106264e683111352001c4e886010c3a185470587af078a07240c489c9089e190a1e5c0b101bd0f264d48007139a263418183c8873b06a41ce43c993a63d944e8423d82121b8c38f823c82bb187c084815c878f021c2a043bf81020eb21dec6010c890eb605280de87570e946e88da50c7e37721d2ce871ba619046d341b7896a0c4c377820f036e0efa17cc96d02c226a216ec2a7135109e623284c4847b28f46b78278847305844b540bf817e) (q (ReplayFast.packedGroup 6 0xabc79483e48067273c019806513860c344f089f505da384c70883e50446382c30087af0e32055a019c8e5139e000c01989ef00ca270c4fb83010c9e1b343dd86dd0f5601244ce8f9b19fe0f9417689810446125c5008cf90d5e07040a582450d0101260748065138627dc01989ef0d9a1eec3d589cf00060c0432781a905d633e435788150bf208841f282ef1d5900ce4e78033133a0c2c04440338002031c06089f70226000c01d898105d606a400380490b221ce401989791eda1ec43838c96809300ec4c080651386012433c41138076085c4c040e980762602063c065138627dc000803b130207c438887bf1e9501964728003092e044c4e783091c2626041758065133a0c0c4aa812f07ca0c6c04482c310c60a3c4f78033018e276c22780e8825f33d44e74113939e0ab44aa40c3822606bc0614119935a1e22089c4c708be38a4780811300d21e4476285ee8227030c0da80cf0f46209206bc07b01ad03f6089812f029d030e01c830b019e2c6478040b5854e191201cc0b500ca00e406784af1e0215245cd858e816b0194741801a80cb02d403280390c2a33d406189b70da61eec3d580fd018a05e400d40fd99ea0b4448a40c3818602d407e82d112b103f603280fd0072185436987bd078a0ef2061c0b500ca00e430a80c30ea627b2061c0651d6e030c18588210f5237c405a80390c2a046436989848233030c2e280650072185467a87af0e321ea46f882e70c021b4c0c88161057a048a062c9671eda26ba061c0b519ea001c06140b58232024c0ff811900723ba467a828b200a001c05a879d02d23cb427e80c4823300e433e8119051617ba08cc0390cfa0cca03ac07512cd045e2ee86a281fb0a7c67f80650072185467a80fd054e259c08b89b70da61eec3d58f6d05a226ba08bc30b053e0c6c1628093007219f47bf40fd99ea02ba007c8f712b2003c3ab40af854e2452032c11719ea001c4da806505e2260c0b080390232255c0038291051626d41538c6b029a072460f8833010203f4057411980ca0b141858f5c822f0194178800719ea00e466e8cf30f3a02bc08b8b72815f0a44145813912ad01960038c6f12ad00e60328039000e02bc08bc2ad12ad03ae6c285c71b0d01963cd8039055a033c06d80dd01c6032c03281da81d31804335865c816f127400340af819e00e408c8159061e208401c811902b203a40b9828303b6125c17682ad022e006c06d80dd014202bc1d0808f07f202dc075823101da17e43cc814a822f33d401c81cf0232056407481730506076c1568319003605cc24b82ed061e036c06e80a1015e0e84047814507f20d0c72980eb01da052c37087b5140233e40b6854f0bf205541188511087e178a074c2ad19ea0a2427881cf022e03a406e415999ea0ab432c86a303a205aa05ac15919ba008e05a8b8b0316008a0e8c6591f81046601c82ad19ea0c3c32981d106321a5c08c81e1922a255405988f683a300e41568cf505023ba40b5c01b122a255447b8341200d00f60b58ec3007a037a0bfc1b31d9504660d781d108b21ad42a68285045e087c1074117861e0a2408c8117041a13c40da817f1049076e01c82ad19ea24e40658172807300e41994197832e1a8434c89fa832f27e434b89f48323055c0ff83b31309055e7c7832481cb058410e8354807300e404940c5922a255c47b883d12a901d64da855b07c900e60c881d1061e33d474c82c3058e0b241788295052e082c062809f01ca01d40e780dd01b600e43ac80e9812a035647b8161122901d6088807503aa0352072c0db074203a43eb40c59d320b0c178830f052a082c072830f095e037406d8825007202741ed80c51d750396187815701ca02220abce9905e20c3c16182950416177467a830f052e073c06e819701b600e400d8087025a042c1d58f3f02ad065e0ed8095032e39bc096801a83b7045400d41d1861e3b720c8c207195505ce187824c82cb028c46c415b8c9e19344fc40b5816a34e20abcd9d1b460ddc6cf414f97ce044c097837117c104be1be821082272f8c6e383751b7903ee62b8149180903de20e841f193103be49780ef08c200ea077c0ef093200ea077ce81007500ce00d8e8313d1000e00389f48003239400088eb0932044a000c0f70206228c47288cb0002379400188c50bf200cc45881ef065100ce46588e5006623b432788a31bca231407d80f7020600041728ee9116e0a847a080ef05ee07e41364113892e03ec07b810311462394000811d11da12c47b440fb81ee040c465800111ca1a6434f88ed0eee23aa07bc8a311ca232c00084ad01ee116c47580fb09821a644768f291c1623143d481151be23d1c36940fb8932239207bc4ad08b616da000c00101f623941f288091145000608988cb01f600043dd87ab01ee239400188eb07ca18d467c88a3055e03fc23083a5028604f437884148227232c07d83e505de4064451400181ee23b41f282ef060e092c7a586d30206231430a8229055216343b786911dde098c07381190eb200040a3833f09cd03ee46580f711da0f9407d81130da6185430d88c50ede0454451411391ca03ec6c887bb0f5617e4472869f19f223aa07dc5f901ee23b4472810301f61a7c805811311d503ee2fc83e5071e03ec07b88c511da3d2c089c7bb0f5633e207dc60f11d503de1f288cb11ca) (ReplayFast.packedGroup 6 0x150434b80ab01d102fe1fe80bf01d312cc13840bf800204c409588b9026e01ec10982cb02f20abc16183210eb63a8c006879d09b2001c043819100061a8c05f87fb01d204642838188817f0ff425a88b905ae1d6c0a280070c2602fc20a41918eb60ff434b86330a5e3fb20c4cd471aea062c6754179800200ec158800102f20204043812b031208ac4194189800e20c40a6c5410d5a31140a68c9a82f30004003829f00ee0f5c4dc896d131a076400b81a9042e068c37c870b03e219842c880c11be20bf43268f4b0e52274c11084b70c7a0f7c1d380d682eb0034705896682e70da41f4417186d211420b6c36907dd05ae1b4833a82d30da41a8416586d20d5a0afc36904a505661b4835282af0da41f3410b86f6042a0aac3750215053e1b9810a82930dc408540fd86da042a07bc0f701f904e625b835c825f16c40db41178cfa045a090c527079d04661bb810a80e301c44c34113807625b2083ce1105de03fc15782cb037d03de07b8c930846374a07ecc8d1b7e10846e040f18c4212ac0848a9714c61f5a075c0dd000103a60b880eb0f9d0396292818906cd02960528480818f0e442a040bf888a09ac22140bb80f63a5a05bc0b7093a0002036c06d133d02d6216846d0855011e5478046816710043c740ab8a861e9a049c461003502367ca8006811333ec04485330a6214b453c40898b3e33b42d0839b021633b41448369024203f2038c98d00db01b40388ad1000501c6483800d0166258a036c907131a268470587a91be23d2c4c58309055a31bc16187770da602ac4cd4065854e26d202ec2a71ad101661788f9f18da13f408c40498466267a006c03b00032324450804911860bfc00088e700260bcc02e869311d215a436987bd0e46019445a830b1c220c6c45e829f05ca088c02c868104f609f40d3810302ea0414106800d05b50196464800111ce2284024801300ba1a4c474810711850176179805d0b8a230c08388e9061a3874282405d9bb222d2000c04911860bfc45088c90c9a0bb402e82a501260abc45e8f290c0223a41868065116a3ba445780b302c2000403882750205019679488e90c9a0cbc7f588ae80bb0bb424b804911862284464805d0d2e23a42b48e311e9622f43dd87bd05de0abc78e87ab0e4622d432e85f901fe099411086b680bb0bb432c864d0092230c17f88a11192000c351830d00ba0a7c1578319117a088c3008e0b01663afc3d487af115e03b438f87290e320f1440781a70492168c05a810302be113430a8487096a079c36c868d04e21a2c72087c680bb232432c86a3061a0bb402488c305fe0c6c00186590c9a0bc417788af117a01b42ad8223054618043d787b50e621c640dd89dc8093232418488a1055a0174457806500020224473808d05860bbc45e860100920c2415686971c1623a43d487771be2040c36980ab822a33a2046c8c918de2282044c2f318ed019615688af19ea039445e405d919205e44504049837222f41538db1066900ce04689ca802f0bac4b64013802e274400b88e7138a255c001803b130600cc4da82e304460a8c02489f102c2017439087030e2e091c0a488470025017640789c48093005c4ab89c511ce00cc00180490f7a1c1402e8f4b032d01764e2805d0c2a186c4fc830d042901764da89c50076260c0b082a304460b8c02e87210e2e0ca412385f901da115c1fa844913d6028c01d8983108e267c07886d313f1017603289c48093005c4ab89c511ce00cc4da80030076260c0b088810e321c8c1948457085e012402e8065870a004a02ec63b1a190126194860304460a8c0b082e3048e0bfc0cb84ab0c3624ec13d827d035606b402e40338076260c7cd86cf1c22267c0cb82cb05f612ac30d86770f761efc3e086dd0e221ba402489f109ee00cc0fa80c103e1012670882cb055e0bbc01d8a3d0182036c07f8bee806727ac15782ef13060ba40518495029603b40e240178006001c45080170d3a02fc0039017114222bc0198255055e02ec0b28007118622d40bb89e10ad20a9460089d9181500ce00388af202e0bcc34e88c3117a0b8c0b2816109423cdc336854f0bf23df438d870711e228bc45a4017800e2322009c831133d000e4aa88e500ca270c05583e50446000c176801701121934009804906260bfc10781a70e523de2009c033133a004c03289c301560f9400182ed0c9a0e72055c033055e273a00bc0170b820122038c223057e0ca40d3823d0e29005e00b807107ca3acc77089f70006001c03289c30d462c84309861b1bd101c6019801713ee001c03289c3055e1a8c590802516cd005e4ce8591006601944e180170c2a19f405583e5055e009403840ab846e00cc03289c305620e247f58980802f031c03289c3133a00cc00386ad00060abc1f2860105ce088c17e864d053e005c4c08f8f0155031e25b8689061a031a009c0131301031e4ce808900ca270c0128a4c8113273c0328089009205d44e1869b13de0424074408980ca00cc024808913860bfc0ba8007053e044c30a812f055e0f94111827b0e421eac063412f86620122063c0c70005044e25a83d119f623d418986891cda112c3568319040e0abc243408982ea27bc04480e9800600cc14f80651386187c13f89cf0e420abc3d580c79c160f92044c0650212270a024c9f7000600cc03289c3139e))) (q (q (ReplayFast.packedGroup 6 0x11601f874b197a009c002803f0016330c65f8395009e057c3a18e2b008a332c31d8339199a333c0d88cc6808b32fc005803f072a013c0138005008a33240af87450eaa13fc03085c50b8e39846678cc709b6198c2c283a902e50186002816d007d011665f800b007e0e540278cbd004e00146618c6d198e011466586410c760ce465d8ccd0e6e1e2c0f18ca300c20592022c00b007e01141ca404f8016330c28d85170a3e33346648ca30f1632ec3208ccb008b3c64667403f8016330c01f8cbf0292001201fc0050016330c2418a9f023232f42668cc4804f33140058cc30bbe106c01f806b07160e4465f841d083e33346348523008a006c24f808f197619046658ccf0bda395427f829b004e19fc6f54045810e000201fc00b1986177c20d807701220114634841f197e0e2c5cb804f007e32ec3208ccb1caa240c07f85d8808b002c0228b97024e0e44618409180ee002c66185df199a0d6420e863f18d232fc65d8129070630c203bc00b0a92006a035ccc50016330c2ef841b00d6006c1a1849f00ee148c0488c69011e32ec49786411996333c72a86971e5d0246035800b1986006c1d485df068632f45cb803102d61cfc363805100f1023e72f828d0266103a03bc00b1986006c2ef8a9f199a0d6430f86190c7e18ec634892312b232ec6678ccb050e13fc0d2813904ee1384331862480d733145cb800b1986177c0168cbf070632f4002803100d633341ac863f18d232ec66780891946014c03c80010d8a001c06e875507aa0f4c0b685c504ad01ae0058cc5172e106c0228141007f00b465f800b198600fc65e838300c70cf4002403f808a31a4028802d197e14940058cc3021600c401f404f808a31a4028802d197e0e0c65e80310a4a01dc0058cc3027e00fe0278ccb007e26f2027c5ed1c92395427f8e61004e0aac1db85d8808b00b465f81a1008a00b465f9025197a00c400281a10016330c02780790d861b147158755137a05b46108cca805b002c661802d02a9013e073804f00a6328c1488124808b00b465f8383197a00c429280770016330c0a18e5f19da332c65189bd00a600fe39f80358d8e01e2016c0770016330c02a8063197a00fc01a841b083e31a43ae8ca31856065428085231976023c796828d1cbe31342e28635199600b404d8001002601e41f580df0d86026403580450dae008407080f2811f002c661812918d2107c01ac0550016330c01a8158807f002c01f8cc280c7002c1a78077066e0e5a01fcccd083a380c01ac7470eca05c2005ccc5001632fc01a8b970726024400286bb197a00fc2308453012a018c0474091806a2e5c1c9800b197e120c54f80050d7632f437680e5012e0242072c035172e0e4c0058cbf000a1aec65e8f2119461024665840b189a1bb465d8267048a2454096845718d2025413789a51e4607240ef88c8812309642334035806a0012037c06f0e7500d60058cbf029e00d4232838d197a00c40a7805500f2006c36283a900df1d540b94035801632fc0a7838d197a00c402a80770002037401a80790d621b0201ac5170a3e33240c38ca280170e1c0058b9700de0012005ca9f0016120c0348387006a039425d8cce806b002c6548069070e116c048400b8a4a0e1c2418a9f006a04dc65484cd00d210c40058131189e20ba09bc005070e2e5c037c7f50fa232f201ac005070e120c54f806f01ca00d45cb87f5080e32f201ac387097e2a7c241825909062a7c2668cbd026e33341c383d51992145403780050a4a3b2c29f8eed199613bc27e8c4d0bd6331c01a8545075e21b415b4137800a14941c38b9b172e1fd43648cbc82631774667412b800e1ab466740b388e2126c740902b0fae1a8415d80b2808f0c3c02340fd85d2325a07dc9cd0496274a019c0171eda15843d88707131a00cc47840f797d61fd40a78db91b86319447a86f681d3000c2ad896c81af1d540ab409b8d2a09e204bc0d7012e026a06bc0d7013604dc0988ed101ee00fc07440f7826e026c76881310f0d03a624c816e81af026c09b85488137026c15680d7010e232206bc09b055a2324055c00701360ab415580ab064e339c1eb89a913a6382c25583070f5237c410186768157026c155800701020ab409581c903aa05741eb89a9139a0c3c4198777039a05342d889d28137026c0008179055e00340438137026202ac20a8fdf01d203dc06b86ed1e061124290847d07b103de0988137082a01ec040808706ce13441a6844907f20d12074c131026e105403d8081010e06047208b15061613440e6834d0526075206bc79d09b21e7406b81490ff5035e6bc8d49031633c2055c09b000205e4157800d0f3a001c03d8087026e06cc0bf8b1506ce136405580d30ff602540a48d7903163522055c179001a0abc3ce8001000e06cc58a808702fe04dc26c809b1c9201ec1b38081025604c4055850b080a0d342f880d7013e03dc4e0899b02ee03ea055c0f703a625fc4d880fd0571026e00080ab03aa026c76a40bf882a0fd422486ec813704dc000808702f20034157879d00f604ac1098131010202ac0ea81470742026c05f818903220fd407441918a821e9c5688542831313643fd8119031102fe0e1834d0a160fd420984d509a21d3c11a8633061a0b7c56883190a0902ae0008179010e04ac09888b907fa0b0c1658321017e) (ReplayFast.packedGroup 6 0xea400f801b05de0abc70881070596115c03340158752001c00f85c50026382c67c8f6d0bf2004447b80c505de0abc7644011801a006a003c01119ea001c0158011000200e4013830300da005c00a8043008a02b44f580a3092a006c01582e50606056c00082ad006227c403087bb0dba3f6c0a580ed047e08ec0eb85df0449011600d82ad00620114147877713cd01163bb897e806300c40004043860600ac4fc8985051e27b200ac011002a003c0088309000200e415680bb06360b0c02180c903920972021c0db0222017a00ac06d002900c60358042802f00ac00880010072009c03689670352085c00b81dd0696003a00bc967005626d44d780c50ac21ec438380fc802324bc036896d000e004400b802b07ae125c4e983070002014405080dd0182032c01887a90f661b8c6f886bf09be03ec3e18105063e010a00bc9d3060e0004043807b008a005a028cbfb0001005e0188e1901f50046036896d000e274c183802b07ae005c0008497002227341e480fb0fbe01cc15587bb0bf2272c3d59019039200c41608b4f03e90046000804300a200444e5405180da25b44c681a900560f5c091805105f1001e568800680db01b40068cf5125d01b6006800102fa006a035c115044d01460008043022a0aac113401f803e24ba020c1dd0001007e020806d00561a9c000803b003e043c02680111afe35cc2a0805301ed0106036802b0d4e000401d810f008235cc158805309ee01ac0f6805080d701ac4dc89d313963f344b6406d80561a9c000803b16be18d46cd806d00830004418804080db2d7c000802b0d4e18d46cd803b0099004640f80c9002101ae01589d080c7349c0c78bc080c3402c4fc4045808a010e035802b00c2232401d832d00861a9c4158063013e007a021c06b005601840368097119201ec08a805f059a018c7a880a90085018e04b81150115010e035802b00c22324196803b003e1a9c040807b01a61ff43d68043013a02f2021c11500d6025c14c802b00c201b4464807b00be0b3c00484b307b610e4021806280db025c464803b065a12cc1698229045e07541d380c91ea202a41ed801f1ece196c031401f8d52013400f406180d6025c08a830900c20002035c45700d63d5478382ab055a0a2c00e842f004501ae08a83f51eaa3e9432b862f02820ab4353829d0276051c08d406180f600e40308c6e80c7001c16e86a7007e35cc0f98c3a80c30b0c02f4053810e02aa028c3a101bd013e4c28161136d013606c800280970b0470240478c0202b2022c45b098d010e24c804b016e011c28c8c7b0d4e01141b180430bce0d1c2f240438096011405b80470a3231ec353811508e63b6c3138435031a010c07f880c8097011c08a847308ea115c2214047808e02dc67a80070d4d011e1c7892e808b02dc23c804519ea1ab2022c38f000615046c6892f004a011c06c4041931a085c4b6403f80e2267a00ec0ef1191001e464803f003a24bc0038b0502b9001e00389d11352382c3d787190c020bb418885b105ba07340e481d5008225b417c8249057a048c13489ca808306bc79d83ac807f001c00e892f07461ab408f815c803b001c4e88311003a3d5c4b6803f00061ab42ad821d10c23ad46c9403f803a24bc28c804a8063001c4e88a011eda153c4e581c905690076497803100760072018c92f1396001c4e8803b006625b2015c0070001007e26989791b25007605d801d003e03240fa401d81ea0074086811103aa037a00ec2ab04520344160805e802b07740158014801f0104007894d1142006c1cf80070162255c5fd8907060600fc018830d1c260a7c00e86e50f5607dc500401d81b60304254800712ae013c0a889151c1618043d783c5003900fe00389570eee402c48a87c10dd2013a007c04111ee003c4838045000e255c4a6804d00622b4401f8757006a1ea405086e303c2013e67a80db04b6248a026c041008a001c4ab801b129a19cc30c8777201624543dd87ab1402153c67a81a514f6006431a84670bbe3252007c041008a001c4ab801b0072093c0bd800f1062000a022c8a10083006c815801b0d3200c402084af0b1600240228145009a077c2a780dd0f4601a415a4045818612bc72880b307f2077a020c01b0a92113434f88a50206126c24b811d0c32402c44b87bb0f7a0bbc3d583c5140219242a7829f00823dac16a8ffc805700ac3f5403f8036000c01f803108e224c201fc8a3000612bc4988003003619cc7ac844d008a0f9467a89251c5200fc4a786350f7a389c00c89ff01e10116001893101f2256c70587a91be200fe49880031c52030c4a78b29121100c649a8031121a229c4ac84af0036126c04687731eb2257c350895d0b16002401f88fd0ab600d402680a108ee391201fc4af016212946958476806b06a410c85b88063256406188a6805b26dc30089f8804f01b44c3400b8016330c01f8b9700c6009c01f8b97001601440298c69194600b40448cba805b00fc5cb80531946015465f853300a231a40058cc30c8218fc6658e631999009e0058cc3005a33346628027007e2e5c0b8876103c6380c0188cbe805b00fc5cb8035197e00b400d83a9198a009c02285011e5a00142e2815901ae1d12022c03f00160e5a01accc5006300fc5cb8383197a00c4013800b198605c401a8766807f00fc02283911989)) (q (ReplayFast.packedGroup 6 0x3e3402980dd14be08142ea4011834e004200ac00d000a001c3b580028027002c009802b004e003400280070006086c00a896b12ce05dc0238d2f1b1206cc0c140158056009c006800700060004002801700a600543b589b4802700ac0058027001a001c00182ad0436004c00bc02b004e00340038003043600040028d6900ca156c00a819f1b0a00a41f64013800a01744b34011819e17046ea400b800200ec003800100fe00140268d8c800b001c015800b0d46000400285270a8200446ac835f1ded004600285270026000401c8185000e20ec2a0400b800a149c0038f110242004c3ec8007000a149c29d850109de3c442a08121005600440058d931aee25e401b83a902d201bc6bf4011800a149c0088013000e04847308f11002e000c10d801904820bbc6ec8d58803300ac00082b3007200fa00bc00700060c740578d731b5a17346d04013925e00460028527000e00040088541002600e47308f110076001c000807f005601346c9832b12f1004e0118011000a149c00982ad15060c12009c007000201fc002812100460044293865b150614ec0128c8b0a0204ac5e98d7b1aee066c02b8d730516366a008c00501723d3c0754005800a004c00e8017000e150400880c707260c8c2f984148027005c00080ef0026005c0028007000200ac18482f119ea0c842a08f5b04021a8c1c58391096e1a2c0f480d312ca39342074013800e007400c801f0026141200fc019002e00741788007000200ac06682cd00960794058801e8033005c00e800d05e200140038001061a3fac709854104020acc1c5808300fa029400c84b507fa1a2c22184411c7e3cbc7034019803208aa00ec01d002f005c002802319a2001c000802b0a8200b41c5839100fa0e4c01780191c7e00c4005892f00660082018c017000a008c01780190002001c2a0807d1c7e0e4c0168cd10056013401880338d460c3425a8b4709fe02fa018c007000600c42e681fc8063356c0c58d1c805f0014003854107260e441c5802d004600bc00d8007009a1fb43c78443001d00be00280070a820e4c1c8838b005a008c668802b00160084351801b125e0c3400385410fda2d1c27f8a68804335dc69c8d931afe016c6bd4017800a008c6688017125e001c0018001005600e42b1803f0436035400540178002001c00b807f00561a8c002854104820e2c041839107263d6c01089ab0829008600084b50c5a1d6422080c91c99005e00280230042005a011c007078e0002010c007071e141200bc007000201fc0158957005a01340748d92802b001c001800106b600d2009c00700561a8a008c0070056406c7094005800e000c0008011000a005c00a80df0a7202c42e6802d176e062c0094017800e000c10d801f002e2edc0c58ba10a0610345f685cb17c9005e00f8007000600ac4bc80170042272c2ac89d0804306bc00382f100b21e240f381670819005e003802b009100160088007000606740cc8193002e00842e485cd000a001c281840d1a99008600f80070002356c6a08cb100fe006c00682af19b9005e00881930332001c0018001002a037c29c80b10b9a00b46584011800e150400180010056005c011800b00220ea406f8539016200b4010818f005e34c42e38d331e32045c20683991a6e140431d8063086e278c1c3873f1a521b1c02a8078804300b40108bca805b001c0158e4a80432ea40058153000e008c2a08003005613d42e38bcd1e32045c206839917a214042f5851d00c6278c39b84910aa215540564011803e005c0058021031e00446984021803e00445e5401f800e00ac2448f108023001c015801112f1005e00385410002005400b84630035005e01580070a0614ec0008541002a122400d800d19ba25c44bc80851b260abc03f401581be02c452d40139742064c6584007800e2b4400a4007925e000400380a70029001e00a8ad1002e17140038013092e000400a89b913963f2c4d482ff04463d1470580ed0f521c7c40789cd096a115c00f810504fa1854377898d051e044a00fc001027a014c09d4017800200ec00a800118fe272c00389b90b8a004c4b68f6d0f521ebc37183c5002e273430f8a3d01820fac08785df0c91005e00a800118fe25b400389cb01fe171400984b509ee0fd422b86d900660c4c2d88d03039a297c77b8021020204ba00ac5c5000e004c000801f002a005c7ee803113da006c255802c806301040038fdd003e005c2e28013000209cc007802d801a384416582af05de03fc083826501a217e4082812d19f203743d480c11e99005e2e280070026005c016800d130a25ac7948966805b000400d817d11ed005e2e280070026005c07680311c161ebc38c87a91be206e400a82ed000200b44e389bf0eee07744e040318b8a001c0098015000226bc4db8915134a12ac30d8f4b0f761ef43e087ab1c4e1ba467c85f9147200c40de86351362042451e80b5085203041a783f103ea04d42fb83dd06920632018c44d0bbe11241fa89b0802f06e42e28013092e000400b89b7134a3d2c3dd86dd0f561f0c50081cb038e00f400540178c0220747054015875200442e280070026125c00a87b30d7e1ea46f880310f8603b400b87af0e320bb47ee802d134a25ac3008163057a08e4192402d80563d2c4db802d009e3df2018c0a3130a3d2c4b54017800e) (ReplayFast.packedGroup 3 0x44000800b0006003c44c400180020034003858f0002001400481df028a0052003c0050012000400580070026077c0a280168027037406d806901c500360068012802b0fe400a401787f20dfa008c007002100060498000802b1f5c00040138f4a0002008ce810001003625c800080171184000400789320002002c45f0001000e22980018002000c00780410035000e4978001800e00ac005901d00160004006802b002600e4001898312d6259c32682ed02ea0bfc79482230f52261400887288007002c009830b000200e40068005000e000c0158015134a26d403a87570f621af410e82a50ba236146b485910052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27676 : (runProg 6 (evenMask 217) (s27676,get4 s27676 0) p27676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u16 (R u15 (R u14 Z778 14) 15) 16)
  have u8 := (R u16 (R u15 (R u14 Z779 14) 15) 16)
  have u32 := (R u16 (R u15 (R u14 Z780 14) 15) 16)
  have u48 := (R u16 (R u15 (R u14 Z781 14) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1172,Z5962,Z1172,Z1172⟩,⟨(R u106 Z2164 106),Z6960,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z2959 60)⟩,⟨⟨Z178,(R Z4701 u48 48),Z178,Z178⟩,⟨Z1385,Z6214,Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R Z7320 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3245⟩,⟨⟨(R u106 Z505 106),(R (R Z4968 u12 12) u32 32),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1566 29),(R (R Z6470 u52 52) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R Z7543 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩,⟨⟨(R Z983 u84 84),(R Z5499 u48 48),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1846,(R Z6658 u52 52),Z1846,Z1846⟩,⟨Z2779,(R (R Z7667 u52 52) u88 88),Z2779,Z2779⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4414,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R Z6008 u52 52),Z1254,Z1254⟩,⟨Z2199,Z7085,Z2199,Z2199⟩,Z3018⟩,⟨⟨Z247,(R (R (R Z4746 u8 8) u12 12) u48 48),Z247,Z247⟩,⟨(R u20 Z1415 20),(R Z6355 u88 88),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7397 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3310⟩,⟨⟨Z562,(R Z4993 u12 12),Z562,Z562⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6510 u52 52),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R Z7565 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3574⟩,⟨⟨(R (R u20 Z1013 20) u52 52),(R Z5580 u48 48),(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R u109 Z1905 109),Z6801,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2812 u39 39),(R (R Z7711 u64 64) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,Z6062,Z1321,Z1321⟩,⟨Z2236,(R Z7152 u52 52),Z2236,Z2236⟩,(R u60 Z3068 60)⟩,⟨⟨Z300,(R Z4843 u8 8),Z300,Z300⟩,⟨(R u93 Z1484 93),Z6392,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2484 u80 80),(R (R Z7504 u88 88) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3351⟩,⟨⟨(R Z616 u80 80),(R Z5020 u12 12),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1737 u42 42),Z6552,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7583,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3642⟩,⟨⟨Z1105,(R Z5693 u48 48),Z1105,Z1105⟩,⟨Z1968,(R Z6819 u88 88),Z1968,Z1968⟩,⟨(R u103 Z2833 103),(R Z7785 u52 52),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4569 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1354,(R Z6122 u88 88),Z1354,Z1354⟩,⟨(R u106 Z2281 106),(R Z7251 u52 52),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3183⟩,⟨⟨Z406,(R Z4892 u8 8),Z406,Z406⟩,⟨Z1500,Z6432,Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z7520,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3458⟩,⟨⟨(R u20 Z894 20),Z5422,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1799,(R (R Z6608 u52 52) u104 104),Z1799,Z1799⟩,⟨Z2754,(R Z7631 u64 64),Z2754,Z2754⟩,Z3725⟩,⟨⟨Z1140,Z5784,Z1140,Z1140⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6850 u52 52),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2887 u104 104),(R (R Z7842 u52 52) u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R Z4070 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4334,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1192,Z5978,Z1192,Z1192⟩,⟨(R u106 Z2176 106),(R Z6979 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u106 Z2982 106)⟩,⟨⟨(R Z188 u84 84),(R Z4706 u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1394,Z6242,Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R Z7341 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩,⟨⟨(R u15 Z531 15),(R Z4975 u12 12),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1580 93),(R Z6478 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z7547,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3533⟩,⟨⟨Z988,(R Z5521 u32 32),Z988,Z988⟩,⟨Z1853,(R (R Z6672 u52 52) u64 64),Z1853,Z1853⟩,⟨Z2783,(R (R Z7675 u52 52) u88 88),Z2783,Z2783⟩,Z3820⟩⟩,⟨⟨⟨Z35,Z4434,Z35,Z35⟩,⟨(R u93 Z1281 93),Z6022,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,(R Z7089 u52 52),Z2212,Z2212⟩,Z3042⟩,⟨⟨Z277,(R Z4803 u8 8),Z277,Z277⟩,⟨Z1440,Z6360,Z1440,Z1440⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7492,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3314⟩,⟨⟨Z594,(R (R Z5002 u12 12) u32 32),Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R Z7569 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩,⟨⟨(R u29 Z1044 29),(R (R Z5603 u32 32) u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z6806 u88 88),Z1924,Z1924⟩,⟨Z2818,(R (R Z7722 u52 52) u64 64),Z2818,Z2818⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4520 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,(R Z6072 u104 104),Z1329,Z1329⟩,⟨Z2240,(R Z7169 u64 64),Z2240,Z2240⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4854 u8 8) u32 32) u48 48),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1488 93),(R Z6402 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z7508 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5027 u12 12),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u106 Z1755 106),(R Z6568 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2714 113),(R Z7599 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3649⟩,⟨⟨Z1113,(R (R Z5712 u32 32) u48 48),Z1113,Z1113⟩,⟨(R Z1972 u104 104),(R (R Z6823 u52 52) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2844,(R (R Z7803 u52 52) u104 104),Z2844,Z2844⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4583,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1358,Z6150,Z1358,Z1358⟩,⟨(R u45 Z2297 45),(R Z7308 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3205⟩,⟨⟨(R u65 Z447 65),(R (R Z4897 u8 8) u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6440,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2518 113),Z7524,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3465⟩,⟨⟨Z929,Z5445,Z929,Z929⟩,⟨Z1818,(R Z6616 u104 104),Z1818,Z1818⟩,⟨Z2764,(R (R Z7637 u52 52) u88 88),Z2764,Z2764⟩,Z3733⟩,⟨⟨(R Z1144 u88 88),(R Z5807 u48 48),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),(R Z6869 u52 52),(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7852 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R (R Z4080 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),Z5988,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2184 106),(R Z7022 u52 52),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u106 Z2992 106)⟩,⟨⟨(R Z192 u84 84),Z4730,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1406,(R Z6270 u52 52),Z1406,Z1406⟩,⟨Z2329,(R Z7375 u104 104),Z2329,Z2329⟩,Z3293⟩,⟨⟨Z546,(R Z4982 u12 12),Z546,Z546⟩,⟨(R u93 Z1592 93),(R Z6487 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2574,(R Z7553 u52 52),Z2574,Z2574⟩,Z3540⟩,⟨⟨(R u20 Z994 20),(R Z5546 u48 48),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1860,Z6694,Z1860,Z1860⟩,⟨Z2787,(R Z7680 u88 88),Z2787,Z2787⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),Z6046,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,Z7093,Z2217,Z2217⟩,(R Z3046 u124 124)⟩,⟨⟨Z289,(R Z4809 u8 8),Z289,Z289⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6370 u104 104),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2411 109),Z7496,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3318⟩,⟨⟨Z605,(R (R Z5008 u12 12) u32 32),Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7573 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3596⟩,⟨⟨(R u93 Z1076 93),(R Z5638 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R Z6810 u104 104),Z1937,Z1937⟩,⟨Z2822,(R Z7731 u64 64),Z2822,Z2822⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4535 u32 32) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,Z6082,Z1335,Z1335⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z7209 u52 52),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z347 u79 79),(R Z4864 u8 8),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1492 93),Z6410,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z7512,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3384⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5045 u12 12),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1786 u39 39),(R Z6580 u52 52),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2736,(R Z7612 u52 52),Z2736,Z2736⟩,Z3689⟩,⟨⟨Z1118,(R (R Z5745 u32 32) u48 48),Z1118,Z1118⟩,⟨(R u103 Z2016 103),(R Z6827 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z7820 u52 52),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩,(R Z4009 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4604 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1369,Z6182,Z1369,Z1369⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7312 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3209⟩,⟨⟨(R u14 Z476 14),(R Z4956 u12 12),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1528 93),(R Z6452 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),(R Z7533 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3501⟩,⟨⟨(R Z933 u84 84),Z5467,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1823,(R (R Z6628 u64 64) u104 104),Z1823,Z1823⟩,⟨Z2771,(R Z7641 u88 88),Z2771,Z2771⟩,Z3756⟩,⟨⟨Z1152,(R Z5855 u48 48),Z1152,Z1152⟩,⟨Z2083,Z6881,Z2083,Z2083⟩,(R u113 Z2928 113),(R (R Z4102 u12 12) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4378 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1205,(R Z5998 u104 104),Z1205,Z1205⟩,⟨(R u106 Z2188 106),Z7054,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4740 u8 8) u12 12) u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,(R Z6292 u64 64),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7386 u52 52),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3300⟩,⟨⟨Z558,(R Z4989 u12 12),Z558,Z558⟩,⟨Z1645,Z6494,Z1645,Z1645⟩,⟨(R u49 Z2588 49),Z7558,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩,⟨⟨(R u20 Z1001 20),Z5555,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1867 u104 104),Z6795,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2796,(R (R Z7686 u64 64) u88 88),Z2796,Z2796⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1309,(R Z6054 u88 88),Z1309,Z1309⟩,⟨Z2229,(R (R Z7117 u64 64) u88 88),Z2229,Z2229⟩,(R Z3050 u124 124)⟩,⟨⟨Z296,(R Z4828 u8 8),Z296,Z296⟩,⟨(R u29 Z1470 29),Z6384,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2467,(R Z7500 u64 64),Z2467,Z2467⟩,Z3327⟩,⟨⟨(R Z612 u80 80),(R Z5015 u12 12),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1733 u42 42),Z6544,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2675 u124 124),(R (R Z7577 u64 64) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3633⟩,⟨⟨Z1095,(R (R Z5658 u32 32) u48 48),Z1095,Z1095⟩,⟨Z1956,Z6815,Z1956,Z1956⟩,⟨(R u103 Z2829 103),(R (R Z7758 u52 52) u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4550 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,(R Z6098 u64 64),Z1347,Z1347⟩,⟨Z2273,Z7224,Z2273,Z2273⟩,Z3158⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4871 u8 8) u48 48),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1496 93),(R Z6420 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R Z7516 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3425⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5050 u12 12) u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1791 u39 39),Z6596,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2748,Z7625,Z2748,Z2748⟩,Z3704⟩,⟨⟨Z1127,(R Z5774 u48 48),Z1127,Z1127⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6831 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2867,(R Z7835 u52 52),Z2867,Z2867⟩,(R Z4034 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4693 u48 48),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1381,Z6198,Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z7316,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u106 Z495 106),(R Z4962 u12 12),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1535 93),(R Z6460 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R Z7539 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3508⟩,⟨⟨(R u20 Z944 20),(R Z5476 u48 48),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1831,Z6646,Z1831,Z1831⟩,⟨Z2775,(R (R Z7654 u52 52) u88 88),Z2775,Z2775⟩,Z3771⟩,⟨⟨Z1164,(R Z5868 u48 48),Z1164,Z1164⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6948,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2946,(R Z4114 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1174,Z5966,Z1174,Z1174⟩,⟨(R u106 Z2165 106),(R Z6963 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u60 Z2961 60)⟩,⟨⟨Z180,(R Z4702 u48 48),Z180,Z180⟩,⟨Z1388,Z6218,Z1388,Z1388⟩,⟨(R u109 Z2321 109),Z7330,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩,⟨⟨(R Z506 u78 78),(R Z4969 u12 12),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6472 u52 52) u88 88),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2552 113),(R Z7544 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨(R Z984 u84 84),(R Z5501 u48 48),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1847,(R Z6660 u52 52),Z1847,Z1847⟩,⟨Z2780,(R (R Z7672 u64 64) u88 88),Z2780,Z2780⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),Z6010,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z7086,Z2209,Z2209⟩,Z3037⟩,⟨⟨(R u14 Z267 14),(R (R Z4747 u8 8) u12 12),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u60 Z1417 60),(R Z6356 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2363 109),(R Z7489 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z563 u79 79),(R (R Z4997 u12 12) u48 48),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6512 u52 52),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R Z7566 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩,⟨⟨(R (R u20 Z1014 20) u52 52),Z5589,(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u109 Z1906 109),Z6803,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2815,(R Z7712 u52 52),Z2815,Z2815⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z6064,Z1322,Z1322⟩,⟨Z2237,(R Z7158 u52 52),Z2237,Z2237⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨(R u15 Z317 15),(R (R Z4844 u8 8) u48 48),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1485 93),Z6396,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7505 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3352⟩,⟨⟨(R Z617 u80 80),(R Z5023 u12 12),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u106 Z1749 106),Z6554,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7586,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3644⟩,⟨⟨Z1107,(R Z5698 u48 48),Z1107,Z1107⟩,⟨Z1969,(R Z6820 u88 88),Z1969,Z1969⟩,⟨Z2835,(R (R Z7786 u52 52) u64 64),Z2835,Z2835⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4570 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,Z6126,Z1355,Z1355⟩,⟨(R u106 Z2283 106),Z7284,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3195⟩,⟨⟨(R u1 Z408 1),(R Z4893 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),Z6434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z7521 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩,⟨⟨Z908,(R Z5426 u48 48),Z908,Z908⟩,⟨(R u103 Z1808 103),(R Z6610 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2757,(R Z7632 u64 64),Z2757,Z2757⟩,Z3726⟩,⟨⟨Z1141,Z5785,Z1141,Z1141⟩,⟨(R u103 Z2029 103),(R (R Z6857 u52 52) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7844,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4074 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4336,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,(R Z5982 u88 88),Z1193,Z1193⟩,⟨(R u106 Z2177 106),Z6990,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u106 Z2989 106)⟩,⟨⟨Z189,(R Z4707 u48 48),Z189,Z189⟩,⟨Z1395,(R Z6246 u88 88),Z1395,Z1395⟩,⟨(R u109 Z2325 109),(R (R Z7342 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩,⟨⟨(R Z536 u12 12),(R Z4977 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1581 93),(R Z6480 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),Z7550,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩,⟨⟨(R u20 Z990 20),(R Z5527 u48 48),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1854,Z6674,Z1854,Z1854⟩,⟨Z2784,(R (R Z7676 u52 52) u88 88),Z2784,Z2784⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4450 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),(R Z6026 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2213,Z7090,Z2213,Z2213⟩,Z3043⟩,⟨⟨Z283,(R Z4804 u8 8),Z283,Z283⟩,⟨Z1442,Z6362,Z1442,Z1442⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7493 u104 104),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R Z3315 u124 124)⟩,⟨⟨Z599,(R (R Z5003 u12 12) u32 32),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6530 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7570 u88 88) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩,⟨⟨(R u29 Z1050 29),(R Z5612 u48 48),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1927,Z6807,Z1927,Z1927⟩,⟨(R u103 Z2819 103),Z7725,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4530 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z6074,Z1330,Z1330⟩,⟨Z2241,Z7174,Z2241,Z2241⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z332,(R (R Z4855 u8 8) u32 32),Z332,Z332⟩,⟨(R u93 Z1489 93),(R Z6403 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),(R Z7509 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3373⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5028 u12 12),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u106 Z1756 106),(R Z6572 u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2719 113),(R (R Z7606 u52 52) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3651⟩,⟨⟨Z1114,(R (R Z5720 u32 32) u48 48),Z1114,Z1114⟩,⟨(R Z1974 u104 104),(R Z6824 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2850,(R (R Z7804 u52 52) u104 104),Z2850,Z2850⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4599,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1359,Z6158,Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z7309,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3206⟩,⟨⟨Z455,(R Z4899 u8 8),Z455,Z455⟩,⟨(R u29 Z1509 29),Z6444,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),(R Z7525 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3489⟩,⟨⟨(R Z930 u84 84),(R Z5449 u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,(R Z6620 u104 104),Z1819,Z1819⟩,⟨Z2768,(R Z7638 u88 88),Z2768,Z2768⟩,Z3735⟩,⟨⟨(R Z1145 u88 88),(R Z5809 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6873 u52 52) u64 64),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u49 Z2895 49),(R Z4088 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),Z5990,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2185 106),Z7029,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z193 u84 84),(R (R Z4736 u8 8) u12 12),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1407,(R Z6272 u52 52),Z1407,Z1407⟩,⟨(R u45 Z2337 45),(R Z7377 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨Z547,(R Z4985 u12 12),Z547,Z547⟩,⟨(R u93 Z1594 93),(R Z6488 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,(R Z7554 u52 52),Z2575,Z2575⟩,Z3550⟩,⟨⟨(R u20 Z995 20),Z5547,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1864,(R Z6710 u64 64),Z1864,Z1864⟩,⟨Z2789,(R (R Z7681 u64 64) u88 88),Z2789,Z2789⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1299 93),Z6048,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2220,(R Z7094 u64 64),Z2220,Z2220⟩,(R Z3047 u124 124)⟩,⟨⟨Z292,(R Z4820 u8 8),Z292,Z292⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6378 u52 52),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7497,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3319⟩,⟨⟨Z606,(R (R Z5010 u12 12) u32 32),Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6538 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7574 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩,⟨⟨(R u93 Z1077 93),(R Z5643 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z6811,Z1940,Z1940⟩,⟨(R u103 Z2823 103),(R Z7735 u52 52),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4536 u32 32) u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1337,Z6084,Z1337,Z1337⟩,⟨(R u106 Z2269 106),Z7210,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z380,(R Z4866 u8 8),Z380,Z380⟩,⟨(R u93 Z1493 93),Z6412,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z7513,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5046 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u39 39),Z6584,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2737,(R Z7619 u52 52),Z2737,Z2737⟩,Z3690⟩,⟨⟨Z1119,(R (R Z5746 u32 32) u48 48),Z1119,Z1119⟩,⟨(R u103 Z2021 103),(R (R Z6828 u64 64) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2864 u64 64),(R Z7821 u52 52),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4608,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1370,(R Z6186 u88 88),Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z7313,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4957 u12 12),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u93 Z1530 93),(R Z6454 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),Z7536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩,⟨⟨Z934,(R Z5468 u48 48),Z934,Z934⟩,⟨Z1825,(R Z6630 u52 52),Z1825,Z1825⟩,⟨Z2772,(R (R Z7642 u64 64) u88 88),Z2772,Z2772⟩,Z3763⟩,⟨⟨Z1154,(R Z5856 u48 48),Z1154,Z1154⟩,⟨(R Z2107 u42 42),(R Z6883 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u113 Z2933 113),(R (R Z4103 u12 12) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4402 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1208 20),(R Z6000 u104 104),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2189,Z7082,Z2189,Z2189⟩,(R u60 Z3006 60)⟩,⟨⟨(R u65 Z226 65),(R (R Z4741 u8 8) u12 12),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1411,Z6350,Z1411,Z1411⟩,⟨(R u109 Z2357 109),(R (R Z7387 u52 52) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3304⟩,⟨⟨(R Z559 u79 79),(R Z4990 u12 12),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6500,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z7559,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3568⟩,⟨⟨(R u20 Z1003 20),(R Z5572 u48 48),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1869 u104 104),(R Z6798 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2802,(R (R Z7687 u64 64) u88 88),Z2802,Z2802⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4494 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1310,(R Z6056 u88 88),Z1310,Z1310⟩,⟨Z2232,(R Z7127 u64 64),Z2232,Z2232⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z297 u78 78),(R Z4832 u8 8),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1473 29),Z6386,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,(R Z7501 u88 88),Z2473,Z2473⟩,Z3333⟩,⟨⟨(R Z613 u80 80),(R (R Z5016 u12 12) u48 48),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1734 u42 42),(R Z6546 u52 52),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7578,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3635⟩,⟨⟨Z1096,(R Z5667 u48 48),Z1096,Z1096⟩,⟨Z1957,Z6816,Z1957,Z1957⟩,⟨(R u103 Z2830 103),Z7761,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4555,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1348,Z6114,Z1348,Z1348⟩,⟨Z2275,(R (R Z7232 u52 52) u88 88),Z2275,Z2275⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4875 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1497 93),(R Z6426 u52 52),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z7517,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5052 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),(R Z6600 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2749,(R Z7626 u64 64),Z2749,Z2749⟩,Z3718⟩,⟨⟨Z1128,(R Z5779 u48 48),Z1128,Z1128⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6833 u52 52),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2868,(R (R Z7839 u52 52) u64 64),Z2868,Z2868⟩,(R Z4042 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z4694 u48 48),Z172,Z172⟩,⟨Z1382,(R Z6202 u104 104),Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z7317,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3237⟩,⟨⟨Z499,(R Z4964 u12 12),Z499,Z499⟩,⟨Z1553,(R (R Z6462 u88 88) u104 104),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R (R Z7540 u52 52) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3510⟩,⟨⟨(R u20 Z945 20),Z5477,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1833,(R Z6652 u64 64),Z1833,Z1833⟩,⟨Z2776,(R (R Z7659 u64 64) u88 88),Z2776,Z2776⟩,Z3773⟩,⟨⟨Z1167,Z5871,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z6951 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2947 60),(R Z4118 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1186,Z5974,Z1186,Z1186⟩,⟨(R u106 Z2170 106),(R Z6965 u52 52),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u106 Z2978 106)⟩,⟨⟨Z182,(R Z4703 u48 48),Z182,Z182⟩,⟨Z1391,(R Z6232 u64 64),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z7332 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3258⟩,⟨⟨Z512,(R Z4973 u12 12),Z512,Z512⟩,⟨(R u29 Z1568 29),(R Z6474 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3530⟩,⟨⟨(R Z985 u84 84),(R Z5502 u48 48),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1848,(R Z6664 u52 52),Z1848,Z1848⟩,⟨Z2781,(R (R Z7673 u52 52) u88 88),Z2781,Z2781⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1261 29),Z6012,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2210,(R Z7087 u104 104),Z2210,Z2210⟩,Z3038⟩,⟨⟨(R Z270 u8 8),(R (R Z4749 u8 8) u12 12),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6358,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2382,Z7490,Z2382,Z2382⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z564 u79 79),(R Z4998 u12 12),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6514,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R Z7567 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3577⟩,⟨⟨(R (R u20 Z1015 20) u52 52),(R Z5593 u48 48),(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6804,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2816 103),(R Z7720 u52 52),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4515 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,Z6066,Z1323,Z1323⟩,⟨Z2238,(R (R Z7162 u52 52) u64 64),Z2238,Z2238⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4845 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1486 93),(R Z6398 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7506 u52 52) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3353⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5024 u12 12) u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1751,Z6562,Z1751,Z1751⟩,⟨(R u49 Z2682 49),(R Z7587 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3645⟩,⟨⟨Z1108,(R Z5700 u48 48),Z1108,Z1108⟩,⟨Z1970,(R (R Z6821 u88 88) u104 104),Z1970,Z1970⟩,⟨Z2840,Z7789,Z2840,Z2840⟩,(R (R Z3976 u8 8) u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4571 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,(R Z6146 u52 52),Z1356,Z1356⟩,⟨Z2286,Z7285,Z2286,Z2286⟩,Z3197⟩,⟨⟨(R u1 Z420 1),(R (R Z4894 u8 8) u48 48),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6436,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2516 113),Z7522,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3462⟩,⟨⟨Z926,Z5434,Z926,Z926⟩,⟨(R u103 Z1809 103),(R Z6612 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2762,(R Z7633 u88 88),Z2762,Z2762⟩,Z3729⟩,⟨⟨(R Z1142 u88 88),Z5788,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,(R Z6858 u104 104),Z2042,Z2042⟩,⟨(R (R Z2890 u88 88) u104 104),Z7846,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R (R Z4078 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4350 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),(R Z5984 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2178 106),(R Z6995 u52 52),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2990⟩,⟨⟨(R Z190 u84 84),(R Z4708 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1396,Z6250,Z1396,Z1396⟩,⟨(R u109 Z2326 109),(R Z7364 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨Z541,(R Z4978 u12 12),Z541,Z541⟩,⟨(R u93 Z1583 93),(R Z6482 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),(R Z7551 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3538⟩,⟨⟨(R u20 Z991 20),(R (R Z5537 u32 32) u48 48),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1858,Z6682,Z1858,Z1858⟩,⟨Z2785,(R (R (R Z7677 u52 52) u64 64) u88 88),Z2785,Z2785⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4451 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),(R Z6028 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,Z7091,Z2214,Z2214⟩,Z3044⟩,⟨⟨Z285,(R Z4807 u8 8),Z285,Z285⟩,⟨Z1445,Z6364,Z1445,Z1445⟩,⟨(R u109 Z2409 109),Z7494,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3316 u124 124)⟩,⟨⟨Z600,(R (R Z5006 u12 12) u32 32),Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6532 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7571 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3593⟩,⟨⟨(R u29 Z1051 29),Z5613,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1934,Z6808,Z1934,Z1934⟩,⟨Z2820,(R Z7726 u64 64),Z2820,Z2820⟩,Z3875⟩⟩,⟨⟨⟨Z87,(R Z4531 u32 32),Z87,Z87⟩,⟨Z1331,(R Z6078 u52 52),Z1331,Z1331⟩,⟨Z2242,(R Z7203 u88 88),Z2242,Z2242⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u103 Z333 103),(R Z4862 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1490 93),(R Z6404 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2498 49),(R Z7510 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3375⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z5042 u12 12) u48 48),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1761,Z6576,Z1761,Z1761⟩,⟨Z2731,(R Z7608 u104 104),Z2731,Z2731⟩,Z3660⟩,⟨⟨Z1116,(R (R Z5738 u32 32) u48 48),Z1116,Z1116⟩,⟨Z1975,(R Z6825 u88 88),Z1975,Z1975⟩,⟨Z2856,(R (R Z7806 u52 52) u104 104),Z2856,Z2856⟩,(R (R Z4006 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4601 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R Z6168 u64 64),Z1360,Z1360⟩,⟨(R u45 Z2302 45),Z7310,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3207⟩,⟨⟨Z459,(R Z4900 u8 8),Z459,Z459⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6448 u64 64),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2521 113),(R Z7531 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩,⟨⟨(R Z931 u84 84),(R (R Z5459 u32 32) u48 48),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,(R Z6624 u104 104),Z1820,Z1820⟩,⟨Z2769,(R Z7639 u88 88),Z2769,Z2769⟩,Z3737⟩,⟨⟨(R Z1147 u88 88),(R Z5810 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u48 48),Z6874,(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R (R Z2054 u8 8) u39 39) u48 48)⟩,(R u113 Z2921 113),(R Z4099 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z5992,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2186 106),(R Z7030 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z2999⟩,⟨⟨Z194,(R (R Z4737 u8 8) u12 12),Z194,Z194⟩,⟨Z1408,Z6286,Z1408,Z1408⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7381,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3298⟩,⟨⟨Z548,(R (R Z4986 u12 12) u48 48),Z548,Z548⟩,⟨(R Z1604 u79 79),(R (R Z6490 u64 64) u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2586 49),(R Z7555 u52 52),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3563⟩,⟨⟨(R u20 Z997 20),Z5550,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1865 u104 104),(R Z6712 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2791,(R (R Z7684 u64 64) u88 88),Z2791,Z2791⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4466,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,Z6050,Z1304,Z1304⟩,⟨Z2223,(R Z7106 u64 64),Z2223,Z2223⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z294 u78 78),(R (R Z4821 u8 8) u48 48),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6380 u52 52),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2420 109),Z7498,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨Z607,(R (R Z5011 u12 12) u32 32),Z607,Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6540 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,(R Z7575 u88 88),Z2660,Z2660⟩,Z3620⟩,⟨⟨(R u93 Z1082 93),(R Z5645 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z6812 u52 52),Z1943,Z1943⟩,⟨(R u103 Z2827 103),(R (R Z7742 u52 52) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4538 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1344,Z6086,Z1344,Z1344⟩,⟨(R u106 Z2270 106),Z7212,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4867 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1494 93),Z6416,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R Z7514 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5047 u12 12) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z6588,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2738,(R Z7621 u52 52),Z2738,Z2738⟩,Z3691⟩,⟨⟨Z1120,(R Z5756 u48 48),Z1120,Z1120⟩,⟨(R u103 Z2022 103),Z6829,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2865 u52 52) u64 64),Z7825,(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩,(R (R Z4031 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4675 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1376,Z6194,Z1376,Z1376⟩,⟨(R u109 Z2314 109),(R Z7314 u52 52),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z488,(R Z4960 u12 12),Z488,Z488⟩,⟨(R u93 Z1531 93),(R Z6456 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),Z7537,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3505⟩,⟨⟨Z936,Z5469,Z936,Z936⟩,⟨Z1827,(R Z6632 u52 52),Z1827,Z1827⟩,⟨Z2773,(R (R Z7646 u52 52) u88 88),Z2773,Z2773⟩,Z3765⟩,⟨⟨Z1155,(R Z5864 u48 48),Z1155,Z1155⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6887,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u113 Z2939 113),(R (R Z4104 u12 12) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4403 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1214 20),Z6002,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2197,(R Z7083 u88 88),Z2197,Z2197⟩,(R u60 Z3007 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z4742 u8 8) u12 12),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z6352,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z7390,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3305⟩,⟨⟨(R Z560 u79 79),(R (R Z4991 u12 12) u32 32),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R Z1654 u88 88),(R Z6502 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2590 49),(R Z7560 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3569⟩,⟨⟨(R u20 Z1006 20),(R Z5577 u48 48),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1870 u104 104),Z6799,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2805,(R Z7691 u52 52),Z2805,Z2805⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4495 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,Z6058,Z1315,Z1315⟩,⟨Z2234,(R Z7139 u52 52),Z2234,Z2234⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z298 u78 78),(R (R Z4833 u8 8) u48 48),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1477 29),Z6388,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2482 u104 104),(R Z7502 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3335⟩,⟨⟨(R Z614 u80 80),(R Z5017 u12 12),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1735,(R Z6548 u52 52),Z1735,Z1735⟩,⟨(R Z2677 u84 84),(R Z7580 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3639⟩,⟨⟨Z1099,Z5668,Z1099,Z1099⟩,⟨Z1960,(R Z6817 u64 64),Z1960,Z1960⟩,⟨Z2831,(R (R Z7770 u52 52) u104 104),Z2831,Z2831⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4556,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,Z6116,Z1349,Z1349⟩,⟨Z2277,(R Z7235 u88 88),Z2277,Z2277⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4889 u8 8) u48 48),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1498 93),(R Z6428 u52 52),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),Z7518,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5053 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1797 103),(R Z6604 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2750,(R Z7629 u64 64),Z2750,Z2750⟩,Z3719⟩,⟨⟨Z1131,(R Z5781 u48 48),Z1131,Z1131⟩,⟨(R (R u103 Z2026 103) u104 104),Z6834,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2871,(R Z7840 u52 52),Z2871,Z2871⟩,(R Z4062 u12 12)⟩⟩,⟨⟨⟨Z174,(R Z4695 u48 48),Z174,Z174⟩,⟨Z1383,(R Z6210 u52 52),Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z7318,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3242⟩,⟨⟨(R u106 Z500 106),(R Z4965 u12 12),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1564 29),(R (R Z6464 u88 88) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),(R Z7541 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3512⟩,⟨⟨Z962,Z5480,Z962,Z962⟩,⟨Z1836,(R Z6654 u52 52),Z1836,Z1836⟩,⟨Z2777,(R (R (R Z7661 u52 52) u88 88) u104 104),Z2777,Z2777⟩,Z3774⟩,⟨⟨Z1169,Z5954,Z1169,Z1169⟩,⟨(R u109 Z2122 109),(R Z6953 u52 52),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2950 60),(R Z4119 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4326 u32 32),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1187,Z5976,Z1187,Z1187⟩,⟨(R u106 Z2173 106),(R (R Z6976 u52 52) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2979⟩,⟨⟨Z185,(R Z4704 u48 48),Z185,Z185⟩,⟨Z1392,Z6240,Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R (R Z7337 u52 52) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3259⟩,⟨⟨(R u15 Z524 15),(R (R Z4974 u12 12) u48 48),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6476 u88 88),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2554 113),(R Z7546 u52 52),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩,⟨⟨(R Z986 u84 84),(R Z5516 u48 48),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1852,(R Z6668 u52 52),Z1852,Z1852⟩,⟨Z2782,(R (R Z7674 u52 52) u88 88),Z2782,Z2782⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4426 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1267 29),Z6014,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2211,Z7088,Z2211,Z2211⟩,Z3041⟩,⟨⟨Z276,(R (R Z4750 u8 8) u12 12),Z276,Z276⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6359,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2394 45),Z7491,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z593,(R Z5001 u12 12),Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7568 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3578⟩,⟨⟨Z1042,(R Z5598 u32 32),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6805 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2817,(R Z7721 u52 52),Z2817,Z2817⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4518 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,(R Z6070 u104 104),Z1328,Z1328⟩,⟨Z2239,Z7165,Z2239,Z2239⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z329,(R (R Z4853 u8 8) u32 32),Z329,Z329⟩,⟨(R u93 Z1487 93),(R Z6400 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7507 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5025 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u106 Z1753 106),(R Z6566 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2708 113),(R Z7591 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3647⟩,⟨⟨Z1111,(R Z5701 u48 48),Z1111,Z1111⟩,⟨(R Z1971 u104 104),(R Z6822 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2843,(R (R Z7797 u52 52) u104 104),Z2843,Z2843⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4572 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,(R Z6148 u52 52),Z1357,Z1357⟩,⟨(R Z2293 u124 124),Z7307,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3198⟩,⟨⟨(R u65 Z434 65),(R (R Z4896 u8 8) u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1507 29),Z6438,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),(R Z7523 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3463⟩,⟨⟨Z927,(R Z5438 u48 48),Z927,Z927⟩,⟨Z1815,(R Z6614 u104 104),Z1815,Z1815⟩,⟨Z2763,(R (R Z7635 u88 88) u104 104),Z2763,Z2763⟩,Z3732⟩,⟨⟨(R Z1143 u88 88),(R Z5802 u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z6863 u52 52),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7848 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R (R Z4079 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4352 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),Z5986,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2183 106),(R Z7016 u52 52),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u106 Z2991 106)⟩,⟨⟨(R Z191 u84 84),Z4714,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1401,Z6254,Z1401,Z1401⟩,⟨(R u109 Z2328 109),(R (R Z7371 u52 52) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3292⟩,⟨⟨Z542,(R (R Z4980 u12 12) u32 32),Z542,Z542⟩,⟨(R u93 Z1590 93),(R Z6484 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R Z7552 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3539⟩,⟨⟨(R u20 Z992 20),Z5542,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1859,Z6684,Z1859,Z1859⟩,⟨Z2786,(R Z7679 u88 88),Z2786,Z2786⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4452 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),Z6038,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2215,Z7092,Z2215,Z2215⟩,Z3045⟩,⟨⟨Z286,(R (R Z4808 u8 8) u48 48),Z286,Z286⟩,⟨Z1451,Z6366,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7495 u52 52),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3317⟩,⟨⟨Z601,(R (R (R Z5007 u12 12) u32 32) u48 48),Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6534,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7572 u52 52) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3594⟩,⟨⟨(R u93 Z1070 93),(R Z5620 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z6809,Z1936,Z1936⟩,⟨(R u103 Z2821 103),Z7730,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3876⟩⟩,⟨⟨⟨Z88,(R (R Z4534 u32 32) u48 48),Z88,Z88⟩,⟨Z1333,(R Z6080 u52 52),Z1333,Z1333⟩,⟨(R u60 Z2250 60),(R Z7207 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u103 Z336 103),(R (R Z4863 u8 8) u48 48),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1491 93),Z6406,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩,⟨⟨(R u16 (R u15 Z733 15) 16),(R Z5043 u12 12),(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨Z1765,(R Z6578 u52 52),Z1765,Z1765⟩,⟨Z2734,(R (R Z7611 u64 64) u104 104),Z2734,Z2734⟩,Z3675⟩,⟨⟨Z1117,(R (R Z5743 u32 32) u48 48),Z1117,Z1117⟩,⟨(R Z1976 u104 104),(R Z6826 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2861 u52 52) u64 64),(R Z7810 u104 104),(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩,(R (R Z4008 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4603 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1368,Z6178,Z1368,Z1368⟩,⟨(R u45 Z2307 45),Z7311,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3208⟩,⟨⟨(R u14 Z465 14),(R (R Z4955 u12 12) u32 32),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1527 93),(R Z6450 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z7532,Z2522,Z2522⟩,Z3500⟩,⟨⟨(R Z932 u84 84),Z5464,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1822,(R (R Z6626 u64 64) u104 104),Z1822,Z1822⟩,⟨Z2770,(R Z7640 u88 88),Z2770,Z2770⟩,Z3739⟩,⟨⟨Z1148,(R Z5853 u48 48),Z1148,Z1148⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z6876,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,(R u113 Z2927 113),(R (R Z4101 u12 12) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1202 20),Z5996,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u106 Z2187 106),Z7039,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z4738 u8 8) u12 12),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,Z6288,Z1409,Z1409⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7383 u52 52),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3299⟩,⟨⟨Z554,(R Z4987 u12 12),Z554,Z554⟩,⟨Z1639,(R (R Z6492 u64 64) u88 88),Z1639,Z1639⟩,⟨(R u49 Z2587 49),(R (R Z7556 u52 52) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3564⟩,⟨⟨(R u20 Z1000 20),(R Z5554 u48 48),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1866 u104 104),(R Z6794 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2794,(R Z7685 u88 88),Z2794,Z2794⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4470 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,Z6052,Z1307,Z1307⟩,⟨Z2224,(R (R Z7112 u52 52) u88 88),Z2224,Z2224⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z295 u78 78),(R Z4822 u8 8),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1469 29),Z6382,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7499,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3326⟩,⟨⟨Z611,(R Z5012 u12 12),Z611,Z611⟩,⟨Z1712,Z6542,Z1712,Z1712⟩,⟨Z2666,(R Z7576 u88 88),Z2666,Z2666⟩,Z3632⟩,⟨⟨(R u93 Z1083 93),(R Z5646 u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,Z6813,Z1949,Z1949⟩,⟨Z2828,(R Z7748 u52 52),Z2828,Z2828⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4546 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1345,Z6094,Z1345,Z1345⟩,⟨(R u106 Z2272 106),(R Z7221 u52 52),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4870 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1495 93),(R Z6418 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),Z7515,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3413⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5049 u12 12) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z6592,Z1789,Z1789⟩,⟨Z2746,(R (R Z7622 u52 52) u64 64),Z2746,Z2746⟩,Z3703⟩,⟨⟨Z1121,Z5757,Z1121,Z1121⟩,⟨(R u103 Z2023 103),Z6830,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2866 u52 52) u64 64),(R Z7833 u52 52),(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩,(R (R Z4032 u8 8) u48 48)⟩⟩,⟨⟨⟨Z141,(R Z4676 u48 48),Z141,Z141⟩,⟨Z1380,Z6196,Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z7315,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u106 Z489 106),(R (R Z4961 u12 12) u48 48),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1533 93),(R Z6458 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),(R Z7538 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩,⟨⟨(R u20 Z941 20),Z5475,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1829,Z6636,Z1829,Z1829⟩,⟨Z2774,(R (R Z7651 u64 64) u88 88),Z2774,Z2774⟩,Z3767⟩,⟨⟨Z1158,(R Z5865 u48 48),Z1158,Z1158⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6918,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2942,(R Z4106 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4404 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z6006 u52 52),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2198,Z7084,Z2198,Z2198⟩,(R u60 Z3009 60)⟩,⟨⟨Z244,(R (R Z4745 u8 8) u12 12),Z244,Z244⟩,⟨Z1413,(R Z6354 u88 88),Z1413,Z1413⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7394 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3306⟩,⟨⟨(R Z561 u79 79),(R Z4992 u12 12),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1655 u80 80),(R Z6504 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2591 49),Z7564,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩,⟨⟨(R (R u20 Z1011 20) u52 52),(R Z5579 u48 48),(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6800 u52 52),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2810 u39 39),(R (R Z7706 u52 52) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4496 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1317,Z6059,Z1317,Z1317⟩,⟨Z2235,(R (R Z7146 u52 52) u104 104),Z2235,Z2235⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z299 u78 78),(R Z4839 u8 8),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6390,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7503 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3337⟩,⟨⟨Z615,(R Z5019 u12 12),Z615,Z615⟩,⟨(R Z1736 u42 42),Z6550,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7582 u52 52),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3641⟩,⟨⟨Z1102,(R Z5675 u48 48),Z1102,Z1102⟩,⟨Z1967,(R Z6818 u88 88),Z1967,Z1967⟩,⟨(R u103 Z2832 103),(R Z7776 u52 52),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1353,Z6118,Z1353,Z1353⟩,⟨(R u106 Z2279 106),Z7243,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4890 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z6430,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),Z7519,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3456⟩,⟨⟨Z883,(R Z5056 u12 12),Z883,Z883⟩,⟨(R u103 Z1798 103),(R (R Z6606 u52 52) u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2751,Z7630,Z2751,Z2751⟩,Z3722⟩,⟨⟨Z1139,(R Z5782 u48 48),Z1139,Z1139⟩,⟨(R (R u103 Z2027 103) u104 104),Z6837,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2877,(R (R Z7841 u52 52) u64 64),Z2877,Z2877⟩,(R Z4066 u12 12)⟩⟩,⟨⟨⟨Z176,(R Z4696 u48 48),Z176,Z176⟩,⟨Z1384,(R Z6212 u52 52),Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R Z7319 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3243⟩,⟨⟨(R u106 Z501 106),(R Z4966 u12 12),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6466 u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2550 113),(R Z7542 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3515⟩,⟨⟨Z979,(R Z5494 u48 48),Z979,Z979⟩,⟨(R Z1843 u52 52),(R Z6656 u52 52),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2778,(R (R (R Z7666 u64 64) u88 88) u104 104),Z2778,Z2778⟩,Z3810⟩,⟨⟨Z1170,Z5958,Z1170,Z1170⟩,⟨(R u109 Z2128 109),Z6956,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z2957 60),Z4314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27676 ok27676)
