import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s21590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7526956208386795044880) (lf 57349) (lf 57349)) (node (lf 1062952877763625100) (lf 918833287546896436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 7969732107153134878732) (lf 53331750412361) (lf 53331750412361)) (lf 16980549861)) (node (node (lf 711647915559436422) (lf 138548129792016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424759956) (lf 917582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1107976775717486630) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3359007)) (node (node (lf 7895918115861830975622) (lf 94568603549726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 101164465455116) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 1153040265016705092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408215)) (node (node (lf 8412526040113757855906) (lf 9298167911833444024360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940561512599404548) (lf 12348489776) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 15638233256) (lf 878307490654584856))) (node (node (node (lf 13221798021) (lf 6420223621556246741008) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 12214403126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298454544) (lf 972855590743572494) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7986913369)) (node (node (lf 9731948684) (lf 9297933715856727310360) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669479) (lf 16845930564) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 972885277557686320) (lf 15101272217) (lf 15101272217)) (lf 3457325)) (node (node (lf 119309428007063) (lf 105563719991326) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 129751902421006) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 8707908152260916215888) (lf 7852597349) (lf 7852597349)) (lf 3342691)) (node (node (lf 6715398561535624495238) (lf 9297978762848117375020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 129754720993336) (lf 48933703852103) (lf 48933703852103)) (lf 68726792233005) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 7084360451406527102992) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 1135012667535769664) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443449541) (lf 828744798566744086) (lf 16443449541) (lf 16443449541)) (lf 2072701)) (node (node (lf 1220755) (lf 100065759117336) (lf 1220755) (lf 1220755)) (node (lf 31339772715033) (lf 1130494776941264932) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 140751447654448) (lf 2056415) (lf 2056415)) (lf 3522871)) (node (node (lf 122056462221454) (lf 123155906297886) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592303) (lf 91269531746326) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 9003074085033454960744) (lf 1892455) (lf 1892455)) (lf 3277173)) (node (node (lf 128105521160357) (lf 11543363628) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 129755660517446) (lf 59928551661581) (lf 59928551661581)) (lf 110620845065368920025317422) (lf 107215269249088))) (node (node (node (lf 13758472325) (lf 79170072281104) (lf 13758472325) (lf 13758472325)) (node (lf 31339638579237) (lf 15033172040) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511405016791359471638) (lf 1044925280483147812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141304157438144)) (node (node (lf 87421443301523) (lf 8265105198911463276568) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719529) (lf 972885279906660420) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321375) (lf 7969885253729721565240) (lf 15101321375) (lf 15101321375)) (lf 3211591)) (node (node (lf 352291) (lf 98967321215016) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 114360215797796) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911015) (lf 3539325)) (node (node (lf 24741897609229) (lf 95665028448302) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 135254426697816) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13577312605488510992464) (lf 639043)))) (node (node (node (node (lf 1204357) (lf 83572547584016) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 12080234548) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 1153022669072302092) (lf 53331750412305) (lf 53331750412305)) (lf 7986896951)) (node (node (lf 783713206178758790) (lf 8264852997332330070040) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 138552827412566) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 8781587019075087368230) (lf 53332287348809) (lf 53332287348809)) (lf 3227941)) (node (node (lf 7896026205551422750854) (lf 8264952079822667284510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 118756651761676) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1153035867104346182) (lf 1876163) (lf 1876163)) (lf 3539287)) (node (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 14496235568) (lf 47834058006599) (lf 47834058006599)) (lf 15906726091) (lf 1134990677303123992))) (node (node (node (lf 2617434119) (lf 6641602564839673528336) (lf 2617434119) (lf 2617434119)) (node (lf 62125695688749) (lf 12214452278) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027423888) (lf 140747018207246) (lf 14027423888) (lf 14027423888)) (lf 7852597305)) (node (node (lf 1543675923) (lf 783709905562746904) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 16846225512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 140750642249776) (lf 761931) (lf 761931)) (lf 3408175)) (node (node (lf 118759605084308) (lf 7896125284738862252062) (lf 118759605084308) (lf 118759605084308)) (node (lf 8389107757) (lf 90169885884436) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 1153051260938453072) (lf 7852564517) (lf 7852564517)) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 864785693971841068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 108864805060676) (lf 57729796874309) (lf 57729796874309)) (lf 139104127590573) (lf 918841537910636588))) (node (node (node (lf 909820592747806859) (lf 810727105280507920) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62126769446929) (lf 1135012667536048192) (lf 62126769446929) (lf 62126769446929)) (node (lf 134154915823812) (lf 1044917583901753366) (lf 134154915823812) (lf 134154915823812)) (lf 14020088513050138345532)) (node (node (lf 99516071190661) (lf 864774698855563288) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 1130538757541249062) (lf 35737953542169) (lf 35737953542169)) (node (lf 137453853360330) (lf 1108004263508508720) (lf 137453853360330) (lf 137453853360330)) (lf 3522875)) (node (node (lf 2080579601) (lf 6420241649148895789096) (lf 2080579601) (lf 2080579601)) (node (lf 4228243487) (lf 114359276273686) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 1153052362329145452) (lf 7986864231) (lf 7986864231)) (lf 3424633)) (node (node (lf 127555698237604) (lf 123156845821996) (lf 127555698237604) (lf 127555698237604)) (node (lf 100344827939109294114947084) (lf 17181491270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040935598) (lf 13087801408))) (node (node (node (lf 25840603766799) (lf 8265060158517142978576) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 1008918473160114252) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 1153029267752779812) (lf 122610110881991) (lf 122610110881991)) (lf 3293443)) (node (node (lf 100615985504407) (lf 1134990677303492632) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703129) (lf 1130531063778312272) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321753) (lf 8560262128882793775160) (lf 6510321753) (lf 6510321753)) (lf 3457353)) (node (node (lf 1400995) (lf 1008898681950765096) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 130852890460196) (lf 140750441906360) (lf 140750441906360)) (lf 9076870068535266164902) (lf 864770297789153296)) (node (node (lf 59926403915789) (lf 9298167915131978907694) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027648652) (lf 135255500439656) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1990771) (lf 15033172035)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084261372214724771856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 1135006070466281524) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 8707836057283482812428) (lf 44535388905489) (lf 44535388905489)) (lf 135805189939383)) (node (node (lf 3288473615) (lf 6715371531134182948888) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 16912449648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 1153056755678101542) (lf 48934106505241) (lf 48934106505241)) (lf 3211559)) (node (node (lf 3825410071) (lf 819742001116659742) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 90169483231246) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 8707908146763358076998) (lf 1892547) (lf 1892547)) (lf 3375457)) (node (node (lf 88859811084653856798556166) (lf 810742495758942252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126458200121538) (lf 16375513136) (lf 126458200121538) (lf 126458200121538)) (lf 1941613) (lf 864777994370547742))) (node (node (node (lf 11208351879) (lf 8264916043329066860560) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622097) (lf 12214730806) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728659) (lf 9076689875064563744782) (lf 1728659) (lf 1728659)) (lf 1693418338862694456)) (node (node (lf 12013723795) (lf 810731501045317656) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 16846340214) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1107994367903711280) (lf 778267) (lf 778267)) (lf 3211569)) (node (node (lf 12617678988) (lf 112160789856286) (lf 12617678988) (lf 12617678988)) (node (lf 16980123837) (lf 107762072190996) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 8781695132953935151192) (lf 15638241477) (lf 15638241477)) (lf 3342703)) (node (node (lf 31339370061863) (lf 94565516771372) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532530700077023300) (lf 129755526299716) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1135037413930598572) (lf 11543273516))) (node (node (node (lf 11610988683) (lf 100065222246416) (lf 11610988683) (lf 11610988683)) (node (lf 3557187603) (lf 112157702848584) (lf 3557187603) (lf 3557187603)) (node (lf 134154915709076) (lf 7969822184643240591382) (lf 134154915709076) (lf 134154915709076)) (lf 1153060609606975724)) (node (node (lf 1482901) (lf 10201137176) (lf 1482901) (lf 1482901)) (node (lf 3825639449) (lf 138004279394352) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 140753058463792) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 6509813777) (lf 774711502401011752) (lf 6509813777) (lf 6509813777)) (node (lf 12819292335) (lf 130851950936086) (lf 12819292335) (lf 12819292335)) (lf 7986798631) (lf 3187075)) (node (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 130855843250256) (lf 114912724082829) (lf 114912724082829)) (lf 62129856946225) (lf 112155421147203))) (node (node (node (lf 81605370723237347941498886) (lf 1008885487811280912) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 1008918474234003532) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 8781623046772594769956) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 118209782161559) (lf 756691606333358110) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992488) (lf 1130538760359821392) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123710025179345) (lf 1153055657374416952) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 29140078338053) (lf 8265060171711282511912) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 107763280150566) (lf 680003) (lf 680003)) (lf 7584161865) (lf 1008885487810928656)) (node (node (lf 90673421238059478307651596) (lf 7084369478396991160372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197523471) (lf 135255768875116) (lf 61028197523471) (lf 61028197523471)) (lf 16577880275) (lf 16913031292)))) (node (node (node (node (lf 11074117765) (lf 711647913478176784) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260774) (lf 8265006136212335362102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 9076473702282449567758) (lf 62128917192777) (lf 62128917192777)) (lf 1112522164304265398)) (node (node (lf 5435957261) (lf 92369177608216) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 16845668388) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 1044936275599491120) (lf 5973286937) (lf 5973286937)) (lf 3326247)) (node (node (lf 5972893717) (lf 864777995108745246) (lf 5972893717) (lf 5972893717)) (node (lf 2056363) (lf 108861181181966) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 8560262142076933308496) (lf 1990851) (lf 1990851)) (lf 3490145)) (node (node (lf 96218610196615) (lf 9297969755648862617644) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 108863999754296) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129722662989) (lf 107212987547678))) (node (node (node (lf 13356032135) (lf 7084333429808762830864) (lf 13356032135) (lf 13356032135)) (node (lf 26941055115281) (lf 1135012667535720512) (lf 26941055115281) (lf 26941055115281)) (node (lf 16443449555) (lf 9076870019049658892302) (lf 16443449555) (lf 16443449555)) (lf 1007723)) (node (node (lf 10268876947) (lf 819738700300075032) (lf 10268876947) (lf 10268876947)) (node (lf 3825655861) (lf 1130531059349127182) (lf 3825655861) (lf 3825655861)) (node (lf 614427) (lf 1062963868517138480) (lf 614427) (lf 614427)) (lf 3359031)) (node (node (lf 12617678988) (lf 10603839518) (lf 12617678988) (lf 12617678988)) (node (lf 1548461) (lf 127553281785876) (lf 1548461) (lf 1548461)) (node (lf 15906676901) (lf 9003083083436616695896) (lf 15906676901) (lf 15906676901)) (lf 3457393)) (node (node (lf 57728185999397) (lf 112161729380396) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 17181474884) (lf 13758980235) (lf 13758980235)) (lf 1957999) (lf 12080144436))) (node (node (node (lf 11611021453) (lf 8265006115321614434320) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 639048) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 7969930271034297679894) (lf 65426915254295) (lf 65426915254295)) (lf 141304224555201)) (node (node (lf 47832447000599) (lf 112160387203096) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 1130517868027969592) (lf 3825541145) (lf 3825541145)) (node (lf 6376054863) (lf 140753461166128) (lf 6376054863) (lf 6376054863)) (lf 3178821)) (node (node (lf 6510092313) (lf 783718701655769128) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 11006246948) (lf 4362543153) (lf 4362543153)) (lf 15638257863) (lf 3416479)) (node (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323589) (lf 127557845188696) (lf 130306155323589) (lf 130306155323589)) (lf 62129722695761) (lf 1135019264605519939))) (node (node (node (lf 96216999387271) (lf 1008885488885170192) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 138552156323916) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 828753594659766310) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)) (node (node (lf 118208171532423) (lf 7527046288075924013086) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845361676440) (lf 1130534364192292972) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709958062288) (lf 8707755023276515573828) (lf 123709958062288) (lf 123709958062288)) (lf 3490127)) (node (node (lf 88255274414894044026257412) (lf 92366493564968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 127554489745446) (lf 1728707) (lf 1728707)) (lf 15638249700) (lf 9664225296)) (node (node (lf 846771849111306380) (lf 105565196386356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523156041) (lf 17181868148) (lf 44535523156041) (lf 44535523156041)) (lf 8389566517) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 684626313432203280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9298077846437966217268) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 936825693676109836) (lf 62127843434569) (lf 62127843434569)) (lf 16980549813)) (node (node (lf 783705509597364358) (lf 6641539518842936737816) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 16912449614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 140748628820006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440927)) (node (node (lf 7896026205551489900690) (lf 8264925058224903012382) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 107761535320076) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 8707908145663846449220) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369609413) (lf 13153894448) (lf 15369609413) (lf 15369609413)) (lf 7449976939) (lf 83567716098072))) (node (node (node (lf 1105927) (lf 7084306408210998558736) (lf 1105927) (lf 1105927)) (node (lf 26941189365801) (lf 8265060179407863906358) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085556881) (lf 1062927584633159694) (lf 123709085556881) (lf 123709085556881)) (lf 7986913337)) (node (node (lf 114358941237388) (lf 94568200896536) (lf 114358941237388) (lf 114358941237388)) (node (lf 135802102669463) (lf 16845946950) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687640) (lf 1044942872669356080) (lf 123159866687640) (lf 123159866687640)) (lf 3506477)) (node (node (lf 119309428007061) (lf 1008893184392626206) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389140541) (lf 135249460641806) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 8781695128555888640080) (lf 7047258181) (lf 7047258181)) (lf 3178857)) (node (node (lf 8486322024707362447522) (lf 100067101294636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 130854232637496) (lf 57729796874311) (lf 57729796874311)) (lf 110016382146554406048989228) (lf 11275624488))) (node (node (node (lf 11476770955) (lf 810727102596153360) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 12885540928) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564237461) (lf 891795194289455126) (lf 14564237461) (lf 14564237461)) (lf 14020088513050675347548)) (node (node (lf 10268876933) (lf 864774696171208728) (lf 10268876933) (lf 10268876933)) (node (lf 3825655849) (lf 1130517866820010022) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 1044953867785797680) (lf 1728715) (lf 1728715)) (lf 3359035)) (node (node (lf 122058542669974) (lf 1134993975838375966) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592287) (lf 101165136543766) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1153051262549065832) (lf 7449944167) (lf 7449944167)) (lf 3252619)) (node (node (lf 101166412513444) (lf 117659287601196) (lf 101166412513444) (lf 101166412513444)) (node (lf 100344827939109294114947140) (lf 130855172161606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040935654) (lf 1008911876090257472))) (node (node (node (lf 13758734477) (lf 79172353982480) (lf 13758734477) (lf 13758734477)) (node (lf 29140480991253) (lf 138546787516488) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 1062939679261065252) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248813248)) (node (node (lf 100615582834835) (lf 117657945423896) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 1130517868967493702) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967038111) (lf 9076689898154307928120) (lf 14967038111) (lf 14967038111)) (lf 3293511)) (node (node (lf 417827) (lf 7084369471799921393704) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 118758262374436) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577781959) (lf 3383707)) (node (node (lf 26941055082509) (lf 11677581358) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 17181638744) (lf 936861435992506508) (lf 936861435992506508)) (lf 13577312605488510795824) (lf 1597518)))) (node (node (node (node (lf 1138823) (lf 6346391609265000529936) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 117659824472116) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434513) (lf 9076680866765797359628) (lf 62127843434513) (lf 62127843434513)) (lf 7986798679)) (node (node (lf 1187857) (lf 711652311524687896) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 1135030259722092640) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 8781623047872106397734) (lf 6510288983) (lf 6510288983)) (lf 3309861)) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 127552744914956) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 8707836089169320017990) (lf 1876131) (lf 1876131)) (lf 3359067)) (node (node (lf 30239724216359) (lf 7084333445201925619756) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 15570108464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726059) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 7084324422609508073488) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622121) (lf 8265105215404137693238) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329734800) (lf 9076626824669780443150) (lf 123159329734800) (lf 123159329734800)) (lf 7852466233)) (node (node (lf 10134659219) (lf 95667712540696) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 16846258284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 972886377069330480) (lf 761883) (lf 761883)) (lf 3457327)) (node (node (lf 253979) (lf 8265060166213724373022) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 91269397528596) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 9076870055333542608976) (lf 6778560549) (lf 6778560549)) (lf 3162479)) (node (node (lf 1384489) (lf 105564659515436) (lf 1384489) (lf 1384489)) (node (lf 57730333745221) (lf 114362363281476) (lf 57730333745221) (lf 57730333745221)) (lf 130307497500845) (lf 1008900880973979692))) (node (node (node (lf 1155085) (lf 9297969740255699828752) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 12885819456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 118761350267028) (lf 1062931982679670806) (lf 118761350267028) (lf 118761350267028)) (lf 114852565098911132447113276)) (node (node (lf 12147957909) (lf 9298023787849274884120) (lf 12147957909) (lf 12147957909)) (node (lf 4362543157) (lf 138001997414448) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 1062977062656868400) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 4362330137) (lf 7084324435803647606824) (lf 4362330137) (lf 4362330137)) (node (lf 12953575607) (lf 118757322850326) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 1153056760509939822) (lf 7449927751) (lf 7449927751)) (lf 3449251)) (node (node (lf 1400875) (lf 11543642156) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 118761215164496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040902830) (lf 5235081283))) (node (node (node (lf 43432789811215) (lf 918813496337596432) (lf 43432789811215) (lf 43432789811215)) (node (lf 93089501971846011145191444) (lf 112157702864972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 8781541981979301953572) (lf 122610110881943) (lf 122610110881943)) (lf 3350935)) (node (node (lf 118208171548823) (lf 10201464856) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973658265) (lf 1130533262801600592) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321745) (lf 9076770962947600744504) (lf 6510321745) (lf 6510321745)) (lf 3375437)) (node (node (lf 1466531) (lf 92366493515816) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 17181212708) (lf 565315) (lf 565315)) (lf 1908841) (lf 918813493921603600)) (node (node (lf 90671650296583557193433100) (lf 123156980039726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028331806791) (lf 17181769832) (lf 61028331806791) (lf 61028331806791)) (lf 7986913395) (lf 15033983072)))) (node (node (node (node (lf 2483134469) (lf 711647910793822224) (lf 2483134469) (lf 2483134469)) (node (lf 105015105872015) (lf 12080513076) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 9076770938758344933388) (lf 62128917192781) (lf 62128917192781)) (lf 135805928259798)) (node (node (lf 5435957263) (lf 7084306412609045069848) (lf 5435957263) (lf 5435957263)) (node (lf 93696104703966975552176150) (lf 16845471756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401625) (lf 882806686598234160) (lf 5973401625) (lf 5973401625)) (lf 3227943)) (node (node (lf 5972893719) (lf 100066161770526) (lf 5972893719) (lf 5972893719)) (node (lf 2056383) (lf 91268994875406) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 1153051260267364422) (lf 1892515) (lf 1892515)) (lf 3408225)) (node (node (lf 88859811120682653817520134) (lf 7527082324569524437036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117661100425350) (lf 16509747248) (lf 117661100425350) (lf 117661100425350)) (lf 62129722712141) (lf 878307491057238046))) (node (node (node (lf 13355835527) (lf 774698308261478416) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 138550679928886) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 8781623034677966864398) (lf 14430134419) (lf 14430134419)) (lf 1693418338057388088)) (node (node (lf 14161207443) (lf 810731503327019032) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 2097403) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 140750776483888) (lf 680011) (lf 680011)) (lf 3244337)) (node (node (lf 1212556) (lf 963857187447881758) (lf 1212556) (lf 1212556)) (node (lf 12685058221) (lf 108861583835156) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 1153049062452035672) (lf 15638241445) (lf 15638241445)) (lf 3375473)) (node (node (lf 57727649128487) (lf 1135001672419442732) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 130855037943876) (lf 5302231115) (lf 5302231115)) (lf 1067481769849749676) (lf 11677491246))) (node (node (node (lf 13758472331) (lf 864770298124697616) (lf 13758472331) (lf 13758472331)) (node (lf 7717953587) (lf 1135019264605519944) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 9076626829067826954262) (lf 1761367) (lf 1761367)) (lf 1153060609606975676)) (node (node (lf 1237015) (lf 918817892102406168) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 138004547862576) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338135) (lf 1071986461069115440) (lf 6510338135) (lf 6510338135)) (lf 3473729)) (node (node (lf 6510092319) (lf 9297933724652820332584) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 135249997512726) (lf 12819292319) (lf 12819292319)) (lf 6912794663) (lf 3219847)) (node (node (lf 11611234443) (lf 864786790799114286) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 134154378182736) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913489) (lf 1008918473160097859))) (node (node (node (lf 87420906365067) (lf 79172354031632) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 9298167931624653324364) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 8707908128071660404772) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 100615985488019) (lf 92369580261406) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 1130537661385048152) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345490649) (lf 1153056756886061112) (lf 141302345490649) (lf 141302345490649)) (lf 3490125)) (node (node (lf 55528894341157) (lf 918826690477129768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 108862791794726) (lf 1614019) (lf 1614019)) (lf 7584161833) (lf 1008885487811190800)) (node (node (lf 90673421238057828838834188) (lf 100067638165556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100948774286038799349235726) (lf 17181802604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243) (lf 5829855753602429288464)))) (node (node (node (node (lf 13221601413) (lf 9297870661063897497616) (lf 13221601413) (lf 13221601413)) (node (lf 1071952929991475342) (lf 9298023804341949300790) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 7969741115451901263886) (lf 53331750363153) (lf 53331750363153)) (lf 135805122822326)) (node (node (lf 44533509398541) (lf 7084324427007554584600) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091751) (lf 16845684774) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 1071957873766367280) (lf 15101272279) (lf 15101272279)) (lf 3375405)) (node (node (lf 5973155865) (lf 7896071241543333707806) (lf 5973155865) (lf 5973155865)) (node (lf 1126004373065187498) (lf 114358739402766) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8929278100447367282850) (lf 8707836094666878156880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 127005338443943) (lf 98967589650476) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 114361557975096) (lf 44535120453701) (lf 44535120453701)) (lf 68727060930637) (lf 963857187447791646))) (node (node (node (lf 891803995751956615) (lf 8264925050528321617936) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 62125695672361) (lf 12885491776) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564352149) (lf 1153052356020912142) (lf 14564352149) (lf 14564352149)) (lf 2072827)) (node (node (lf 99516071190675) (lf 7896026202248525037592) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558569) (lf 1130534357884059662) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 1071971067906097200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408183)) (node (node (lf 1302559) (lf 8265105202209998159902) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 129752305074196) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 9076870059731589120088) (lf 16443547845) (lf 16443547845)) (lf 3482023)) (node (node (lf 57728186064937) (lf 1008900880974069804) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053954476615417994) (lf 114362497499206) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129856929839) (lf 12214362166))) (node (node (node (lf 13758505101) (lf 864770300809052176) (lf 13758505101) (lf 13758505101)) (node (lf 12282388627) (lf 1008923970718318664) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 9002947939163911618582) (lf 65426780905495) (lf 65426780905495)) (lf 17249042656)) (node (node (lf 47830836371463) (lf 963853888912998424) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288719541) (lf 1130522266074546232) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 140753863868464) (lf 6376054815) (lf 6376054815)) (lf 3195205)) (node (node (lf 6510092305) (lf 6715425583125804515368) (lf 6510092305) (lf 6510092305)) (node (lf 11806208975238779568176) (lf 101166076067876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15638257831) (lf 3441021)) (node (node (lf 8633859947400709554314) (lf 95662746697774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 129756868477016) (lf 114912724033677) (lf 114912724033677)) (lf 62129722695729) (lf 13690830915))) (node (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 14362001486) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 936839987327270950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277079)) (node (node (lf 118209782210711) (lf 7895981169550786134046) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 1108016358472204398) (lf 499763) (lf 499763)) (node (lf 140752589668568) (lf 9002902928456405270596) (lf 140752589668568) (lf 140752589668568)) (lf 3539279)) (node (node (lf 99517413531813) (lf 11274928168) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 129753513033766) (lf 1613893) (lf 1613893)) (lf 128108541542568) (lf 13087408144)) (node (node (lf 1062952877763674276) (lf 98963563282484) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 17181884534) (lf 53331750412365) (lf 53331750412365)) (lf 7852564533) (lf 6715299469142098378768))))) (node (node (node (node (node (lf 1106053) (lf 684626315713904656) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 112162266251316) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523123217) (lf 972854491231944716) (lf 44535523123217) (lf 44535523123217)) (lf 1135041812513980596)) (node (node (lf 783713206245908618) (lf 711652308840333336) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424645268) (lf 123159664394326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 7969885243834116915238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 783713204097630238) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 108861046964236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 9076870048736472842308) (lf 1925349) (lf 1925349)) (lf 3473751)) (node (node (lf 8412526037914533249156) (lf 1134999473396514856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 13288128560) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 109412288176133265261412394) (lf 107212584845336))) (node (node (node (lf 2617368583) (lf 92368640737296) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 9298077847537477845046) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097868) (lf 1071934784022118414) (lf 15034097868) (lf 15034097868)) (lf 7986683961)) (node (node (lf 13959831694) (lf 7084333434206809341976) (lf 13959831694) (lf 13959831694)) (node (lf 135801968418967) (lf 16846028880) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 1062957271447273520) (lf 778333) (lf 778333)) (lf 3522861)) (node (node (lf 118757524684948) (lf 86868935376926) (lf 118757524684948) (lf 118757524684948)) (node (lf 4094074925) (lf 17181032462) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1153049061915164752) (lf 7047258149) (lf 7047258149)) (lf 3211625)) (node (node (lf 8486285992611741450374) (lf 864785691287486508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 135252279214136) (lf 57730333745223) (lf 57730333745223)) (lf 139104127639725) (lf 810742495423397932))) (node (node (node (lf 13624254603) (lf 7527082309176361648144) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 117660629778496) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443449493) (lf 936831191234248726) (lf 16443449493) (lf 16443449493)) (lf 14020088513050675347516)) (node (node (lf 12147957909) (lf 7527136356769936703512) (lf 12147957909) (lf 12147957909)) (node (lf 3825655833) (lf 1130522264866586662) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1062968266563715120) (lf 2056403) (lf 2056403)) (lf 3391803)) (node (node (lf 122058542669966) (lf 10604118046) (lf 122058542669966) (lf 122058542669966)) (node (lf 4228309039) (lf 107762206408726) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 1153052362060709992) (lf 7047274567) (lf 7047274567)) (lf 3375481)) (node (node (lf 127554691580068) (lf 1008900882047959084) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 134153707094086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 131407344877742) (lf 1135012667535679552))) (node (node (node (lf 7527046280383705464964) (lf 1134986279256653840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 917576) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 1071946878650023972) (lf 119311441748167) (lf 119311441748167)) (lf 141304157438144)) (node (node (lf 118207768879251) (lf 1008889886931681304) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107875993) (lf 1130533262130511942) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 9076734934150581715000) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 1351843) (lf 100066832859176) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 127554355527716) (lf 140750441922748) (lf 140750441922748)) (lf 16577781927) (lf 711647910458277904)) (node (node (lf 59926672416805) (lf 963865985285799982) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062963875027697804) (lf 129757942218856) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13577312605488242360368) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 6420178585559972954128) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169894) (lf 9298167918430513791028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 9002902897670079692812) (lf 53331750395977) (lf 53331750395977)) (lf 7986667575)) (node (node (lf 1140973581) (lf 86871619387416) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508503) (lf 15033303136) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 9076870032243798425638) (lf 53332287348761) (lf 53332287348761)) (lf 3326245)) (node (node (lf 1677910037) (lf 7084369466302363254814) (lf 1677910037) (lf 1677910037)) (node (lf 2056381) (lf 129751768203276) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 9076770970644182138950) (lf 1925351) (lf 1925351)) (lf 3391835)) (node (node (lf 56628540203047) (lf 783720900679024684) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 15838576688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943819) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 774698305577123856) (lf 4765048839) (lf 4765048839)) (node (lf 26941189333009) (lf 117659958689846) (lf 26941189333009) (lf 26941189333009)) (node (lf 15034097808) (lf 7305793436785970806798) (lf 15034097808) (lf 15034097808)) (lf 7047159865)) (node (node (lf 12013707411) (lf 6715425574329711493144) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 16846274670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1044943972181000240) (lf 778323) (lf 778323)) (lf 3522863)) (node (node (lf 221195) (lf 918821192918990878) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 9932505108) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1153055658985029712) (lf 15906709733) (lf 15906709733)) (lf 3285391)) (node (node (lf 26940786663461) (lf 918828887084433452) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 118760409858116) (lf 57730333810761) (lf 57730333810761)) (lf 139104127393965) (lf 107213927350316))) (node (node (node (lf 42334217707533) (lf 98965710602256) (lf 42334217707533) (lf 42334217707533)) (node (lf 91882494582086001678942224) (lf 138551351017536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134154915823764) (lf 1107967979624464406) (lf 134154915823764) (lf 134154915823764)) (lf 141304224719085)) (node (node (lf 12147925125) (lf 105563317338136) (lf 12147925125) (lf 12147925125)) (node (lf 31339638497305) (lf 138002668585008) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389402717) (lf 1071984262045827120) (lf 8389402717) (lf 8389402717)) (lf 3375425)) (node (node (lf 6509813785) (lf 774711499716657192) (lf 6509813785) (lf 6509813785)) (node (lf 12953575599) (lf 127553416003606) (lf 12953575599) (lf 12953575599)) (lf 7449927719) (lf 3506553)) (node (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 127557308317776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856946281) (lf 589891))) (node (node (node (lf 43433863553039) (lf 9298077826646756917264) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 13690847308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 9002902910864219226148) (lf 135804250415303) (lf 135804250415303)) (lf 3416479)) (node (node (lf 100615582834823) (lf 138548666662936) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288604825) (lf 1130534362313244752) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288977) (lf 1153040264211398712) (lf 6510288977) (lf 6510288977)) (lf 3391821)) (node (node (lf 1351717) (lf 1134999473396187176) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 11140464678) (lf 581699) (lf 581699)) (lf 7584161895) (lf 79170072240144)) (node (node (lf 90673421238059478307651620) (lf 11677859886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 130857722298476) (lf 44535523106831) (lf 44535523106831)) (lf 16577896691) (lf 917571)))) (node (node (node (node (lf 4630814725) (lf 711647911196475408) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 138550545711156) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 7305586271203111387150) (lf 53331750395921) (lf 53331750395921)) (lf 135805928259766)) (node (node (lf 44533509398543) (lf 756688307798474776) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407757334) (lf 16845488142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 891813885987192880) (lf 6510288969) (lf 6510288969)) (lf 3260711)) (node (node (lf 48932092846103) (lf 864777994706092062) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 9529851918) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 9003083073541012045894) (lf 1990891) (lf 1990891)) (lf 3440993)) (node (node (lf 88859811120685952352403462) (lf 8264952087519248678956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 2097200) (lf 126457193447558) (lf 126457193447558)) (lf 68726792478797) (lf 918821190502998046))) (node (node (node (lf 11208417415) (lf 9297933711458680799248) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688721) (lf 963875879145504832) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309182611) (lf 9076770939857856561166) (lf 16309182611) (lf 16309182611)) (lf 1693417238545760312)) (node (node (lf 945853788350218387) (lf 98966247473176) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772813353) (lf 1130494775464869902) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007699) (lf 972891874627551280) (lf 1007699) (lf 1007699)) (lf 3391797)) (node (node (lf 1540244) (lf 1008893184392675358) (lf 1540244) (lf 1540244)) (node (lf 1548469) (lf 114359142055956) (lf 1548469) (lf 1548469)) (node (lf 16443613413) (lf 8781713147352444665944) (lf 16443613413) (lf 16443613413)) (lf 3408241)) (node (node (lf 57728185999399) (lf 11543314476) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181279307) (lf 134153572876356) (lf 7181279307) (lf 7181279307)) (lf 1135037413930401964) (lf 864790088998453300))) (node (node (node (lf 9731940485) (lf 7527136352371890192400) (lf 9731940485) (lf 9731940485)) (node (lf 7717969971) (lf 13690830920) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254343) (lf 1153022669743390742) (lf 65426915254343) (lf 65426915254343)) (lf 1153060609606910140)) (node (node (lf 30238650343447) (lf 918817894384107544) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543145) (lf 138004682096688) (lf 4362543145) (lf 4362543145)) (node (lf 6510338127) (lf 140753326932016) (lf 6510338127) (lf 6510338127)) (lf 3522881)) (node (node (lf 4362280977) (lf 6715398561528040243240) (lf 4362280977) (lf 4362280977)) (node (lf 12819226783) (lf 17181098006) (lf 12819226783) (lf 12819226783)) (lf 16040927463) (lf 3375485)) (node (node (lf 15772000427) (lf 8265006131814288850990) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 135253889826896) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457) (lf 112157702848579))) (node (node (node (lf 96216999387275) (lf 9664315408) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 123158993305676) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164759) (lf 9076870031144286797860) (lf 135804116164759) (lf 135804116164759)) (lf 3383707)) (node (node (lf 118208171532435) (lf 6420241643651337650206) (lf 118208171532435) (lf 118208171532435)) (node (lf 833265998702641304) (lf 1130533264412213352) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345490641) (lf 7674737355146901635140) (lf 141302345490641) (lf 141302345490641)) (lf 3359055)) (node (node (lf 88255274378863047984037892) (lf 9298077839840896450600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 114360350015526) (lf 1630403) (lf 1630403)) (lf 7047028777) (lf 79172353941520)) (node (node (lf 90673421238059478307602444) (lf 864790089333997620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465358) (lf 135255903092846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007157) (lf 6346364587667236257808)))) (node (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 105565330604086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843385361) (lf 1153012773601722382) (lf 62127843385361) (lf 62127843385361)) (lf 1112522164304265398)) (node (node (lf 5436219409) (lf 7895981166252251250712) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 2056240) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384921) (lf 1107986671322202160) (lf 14564384921) (lf 14564384921)) (lf 3391789)) (node (node (lf 10330573028832560988180) (lf 864777997390446622) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 118756785979406) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 8781623070961850581072) (lf 1876069) (lf 1876069)) (lf 3162467)) (node (node (lf 127004935774343) (lf 819749695013699628) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166964805) (lf 118759604551736) (lf 48933166964805) (lf 48933166964805)) (lf 68727060930605) (lf 1008893184392585246))) (node (node (node (lf 1006739467) (lf 783705507516235792) (lf 1006739467) (lf 1006739467)) (node (lf 35737416605713) (lf 918839882334961728) (lf 35737416605713) (lf 35737416605713)) (node (lf 16443400389) (lf 1153051256911921172) (lf 16443400389) (lf 16443400389)) (lf 2056435)) (node (node (lf 10268876947) (lf 8264961083723387158552) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 82466593529878) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 1098992666072973360) (lf 1827027) (lf 1827027)) (lf 3424567)) (node (node (lf 86441664369572064459407374) (lf 117658348077086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2072765) (lf 130851816718356) (lf 2072765) (lf 2072765)) (node (lf 16443547813) (lf 1153056759033544792) (lf 16443547813) (lf 16443547813)) (lf 3506545)) (node (node (lf 101716168335525) (lf 94565516820524) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 118760544075846) (lf 1679437) (lf 1679437)) (lf 62129856700463) (lf 107215269199936))) (node (node (node (lf 112711552868493) (lf 9298023783451228373008) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308953267) (lf 14362001480) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 1153049058022850582) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249042624)) (node (node (lf 47832447049751) (lf 83570400542744) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 140754334187576) (lf 101717107974313) (lf 101717107974313)) (node (lf 6375989279) (lf 140753998102576) (lf 6375989279) (lf 6375989279)) (lf 3293509)) (node (node (lf 303139) (lf 7084360464600666636328) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 107763145932836) (lf 141300197728441) (lf 141300197728441)) (lf 16577847527) (lf 3473789)) (node (node (lf 1417261) (lf 11677532206) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 130856380121176) (lf 130306155323533) (lf 130306155323533)) (lf 62129722499121) (lf 7516831811))) (node (node (node (lf 96217938911371) (lf 1134986279256981520) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 123152819290190) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 972868784883105830) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424537)) (node (node (lf 118209782145159) (lf 774706004842872862) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 91268860657676) (lf 499755) (lf 499755)) (node (lf 140752589668560) (lf 1153035866970128452) (lf 140752589668560) (lf 140752589668560)) (lf 3178833)) (node (node (lf 95119098552453) (lf 117659019165736) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336097181701) (lf 130853024677926) (lf 42336097181701) (lf 42336097181701)) (lf 128108541542568) (lf 711652308504789016)) (node (node (lf 1062944631225090188) (lf 12080185396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434573) (lf 639588116121894924) (lf 62127843434573) (lf 62127843434573)) (lf 13724936101522781798452) (lf 7084234350616960499728))))) (node (node (node (node (node (lf 1138821) (lf 9297843639466133225488) (lf 1138821) (lf 1138821)) (node (lf 61026184060967) (lf 1008905279020580916) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192783) (lf 140746883989516) (lf 62128917192783) (lf 62128917192783)) (lf 2023543)) (node (node (lf 783713206245908614) (lf 711652309242986520) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1499191) (lf 14362214486) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8560226090190170095654) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 7896026205551489900678) (lf 95668115193886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 114358605185036) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 8560226107782356140102) (lf 1990885) (lf 1990885)) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 11275206696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 13959299120) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 107212584894488))) (node (node (node (lf 4764852231) (lf 6420241635954756255760) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365777) (lf 112162400469046) (lf 26941189365777) (lf 26941189365777)) (node (lf 123159329734800) (lf 1107963581577953294) (lf 123159329734800) (lf 123159329734800)) (lf 7852597337)) (node (node (lf 13959831692) (lf 7895990173451506008088) (lf 13959831692) (lf 13959831692)) (node (lf 7010591510958326464662) (lf 16846094424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1071964470836232240) (lf 761939) (lf 761939)) (lf 3359023)) (node (node (lf 118759605084310) (lf 10603790366) (lf 118759605084310) (lf 118759605084310)) (node (lf 8389107765) (lf 82473304375316) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 8781713142954398154832) (lf 7315693605) (lf 7315693605)) (lf 3359083)) (node (node (lf 8486322021408760414342) (lf 7527136367765052981292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852101) (lf 17181376568) (lf 48933703852101) (lf 48933703852101)) (lf 130307900154029) (lf 864785690951942188))) (node (node (node (lf 13624270987) (lf 810727102998806544) (lf 13624270987) (lf 13624270987)) (node (lf 62125695639569) (lf 123158187999296) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443285653) (lf 972859988790083606) (lf 16443285653) (lf 16443285653)) (lf 14020088513050675216444)) (node (node (lf 1253525) (lf 864774696573861912) (lf 1253525) (lf 1253525)) (node (lf 35737953542185) (lf 1130533259983028262) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 1071975465952673840) (lf 2056395) (lf 2056395)) (lf 3473723)) (node (node (lf 999903581552427150) (lf 138549069316126) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309023) (lf 108861718052886) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 1153056760107286632) (lf 7047274535) (lf 7047274535)) (lf 3408249)) (node (node (lf 127555698237606) (lf 9298167914032467279916) (lf 127555698237606) (lf 127555698237606)) (node (lf 100344827885064449117683724) (lf 135253218738246) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 131407344877742) (lf 12885450816))) (node (node (node (lf 1171471) (lf 9664266256) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 16912449608) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 140748494602276) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 87421443301511) (lf 123155503644696) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703145) (lf 1130522267685158992) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338137) (lf 1153035866164822072) (lf 6510338137) (lf 6510338137)) (lf 3424585)) (node (node (lf 1368227) (lf 864783494948585512) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 129753378816036) (lf 140750441922744) (lf 140750441922744)) (lf 15503777959) (lf 774698305241579536)) (node (node (lf 59926672416781) (lf 117659421818926) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062962225558880396) (lf 130857453863016) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13577312604388730732592) (lf 1135030259721961539)))) (node (node (node (node (lf 1204363) (lf 6715326490739862650896) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 123157382692916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418185) (lf 9076689873965052117004) (lf 62127843418185) (lf 62127843418185)) (lf 65428660084791)) (node (node (lf 44531361898509) (lf 6641584554839210524696) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 138553498501216) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1153052357631524902) (lf 5973401673) (lf 5973401673)) (lf 3162407)) (node (node (lf 48929945346069) (lf 8264961087021922041886) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 17181016076) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 1153040265150922822) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044231) (lf 15972810800) (lf 127008023044231) (lf 127008023044231)) (lf 16040943787) (lf 774706001822973982))) (node (node (node (lf 10134610055) (lf 7527046280379342618640) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688745) (lf 123157516910646) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761491) (lf 7969885230639977381902) (lf 1761491) (lf 1761491)) (lf 1693418338862825528)) (node (node (lf 14161191059) (lf 7084360455804573614104) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 16846323828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 1062958370958917680) (lf 778315) (lf 778315)) (lf 3178801)) (node (node (lf 12684796045) (lf 9298077834343338311710) (lf 12684796045) (lf 12684796045)) (node (lf 1581245) (lf 101165002326036) (lf 1581245) (lf 1581245)) (node (lf 16443580645) (lf 8707908156658962727000) (lf 16443580645) (lf 16443580645)) (lf 3309935)) (node (node (lf 57727112241189) (lf 94563235069996) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 127556503011396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135037413930598604) (lf 1135001672419401772))) (node (node (node (lf 9731940491) (lf 819734302253563920) (lf 9731940491) (lf 9731940491)) (node (lf 3691421747) (lf 112155421147208) (lf 3691421747) (lf 3691421747)) (node (lf 134154513055892) (lf 7305739397988488773654) (lf 134154513055892) (lf 134154513055892)) (lf 141304224653501)) (node (node (lf 1220741) (lf 83570400493592) (lf 1220741) (lf 1220741)) (node (lf 3825639465) (lf 138003205521456) (lf 3825639465) (lf 3825639465)) (node (lf 8389369933) (lf 1108013059601662000) (lf 8389369933) (lf 8389369933)) (lf 3408193)) (node (node (lf 4362330129) (lf 7527046293573482151976) (lf 4362330129) (lf 4362330129)) (node (lf 12953575583) (lf 129752439291926) (lf 12953575583) (lf 12953575583)) (lf 7986798663) (lf 3539321)) (node (node (lf 7181033515) (lf 98967723868206) (lf 7181033515) (lf 7181033515)) (node (lf 114912724082885) (lf 129756331606096) (lf 114912724082885) (lf 114912724082885)) (lf 62129856946257) (lf 1597512))) (node (node (node (lf 43433863667727) (lf 112159850332176) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 117661435084876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 8707836070477622345764) (lf 119311441649815) (lf 119311441649815)) (lf 3449251)) (node (node (lf 118207768879239) (lf 7084306415907579953182) (lf 118207768879239) (lf 118207768879239)) (node (lf 7084382990303170461848) (lf 1130537660848177232) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12986944728738600517712) (lf 8781695115361749106744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440973)) (node (node (lf 29140078370853) (lf 11274879016) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 101166210285606) (lf 614467) (lf 614467)) (lf 7584161893) (lf 963849490866397200)) (node (node (lf 90673421184014633310388236) (lf 138550143057966) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 61028331806735) (lf 134156257230956) (lf 61028331806735) (lf 61028331806735)) (lf 16443662515) (lf 16912449603)))) (node (node (node (node (lf 10000375941) (lf 8264852992934283558928) (lf 10000375941) (lf 10000375941)) (node (lf 855780147877691534) (lf 864791188845625398) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418129) (lf 7969669057857863204878) (lf 62127843418129) (lf 62127843418129)) (lf 135805928128694)) (node (node (lf 3288473613) (lf 9297915701458217795608) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 16845553686) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288921) (lf 936849882931986480) (lf 6510288921) (lf 6510288921)) (lf 3309863)) (node (node (lf 3825410069) (lf 7527136360068471586846) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 107761669537806) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 9076870049835984470086) (lf 1925315) (lf 1925315)) (lf 3473761)) (node (node (lf 100617059377319) (lf 810742498443296812) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 107764488110136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792478765) (lf 86866653634590))) (node (node (node (lf 13355901063) (lf 94567664025616) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605737) (lf 105560633049152) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352197) (lf 8781713106670514438158) (lf 14564352197) (lf 14564352197)) (lf 1024123)) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 137998239137806) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 1044949469739221040) (lf 1007691) (lf 1007691)) (lf 3424565)) (node (node (lf 1540236) (lf 86868935426078) (lf 1540236) (lf 1540236)) (node (lf 16980091061) (lf 118757188632596) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 1153051261475323992) (lf 15906676933) (lf 15906676933)) (lf 3441009)) (node (node (lf 57727649128485) (lf 8265060173910305767468) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 135253084520516) (lf 15772262603) (lf 15772262603)) (lf 1135037413527748780) (lf 1135006070465912884))) (node (node (node (lf 95117487743109) (lf 864770298527350800) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 7516831816) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 9002893895968383074326) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703804)) (node (node (lf 47830836387863) (lf 9298077831044803428376) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 138005219033136) (lf 4362543129) (lf 4362543129)) (node (lf 6510338079) (lf 1108016358136594480) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 6509764625) (lf 7084333443002902364200) (lf 6509764625) (lf 6509764625)) (node (lf 1581121) (lf 91270471270436) (lf 1581121) (lf 1581121)) (lf 16577798375) (lf 3391869)) (node (node (lf 11745452171) (lf 864786793483468846) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 17181573200) (lf 130305886871693) (lf 130305886871693)) (lf 62129856716849) (lf 112163273179212))) (node (node (node (lf 87420906365063) (lf 117657408552976) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 13691125836) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 1153056755543883812) (lf 135804653068487) (lf 135804653068487)) (lf 3391755)) (node (node (lf 100615985488007) (lf 7084324430306089467934) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495894168) (lf 1071986461069115419) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 141302345441489) (lf 7969885260326791331908) (lf 141302345441489) (lf 141302345441489)) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 112161460944936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 118758396592166) (lf 1663171) (lf 1663171)) (lf 108807456308923179341512744) (lf 1134986279256612880)) (node (node (lf 130303739076749) (lf 7527136372163099492404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 17181818990) (lf 1712209) (lf 1712209)) (lf 7852679221) (lf 6420151563962208682000)))) (node (node (node (node (lf 13221666949) (lf 6346436645261274316816) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 100063074910262) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 936826793187737614) (lf 62128917192721) (lf 62128917192721)) (lf 7986913385)) (node (node (lf 114908697059469) (lf 774702706307989528) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107859607) (lf 16845832248) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 891820483057057840) (lf 123709622509721) (lf 123709622509721)) (lf 3440941)) (node (node (lf 101715094462613) (lf 9298023791147809767454) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 127552879132686) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 9076770976141740277840) (lf 7315726437) (lf 7315726437)) (lf 3309923)) (node (node (lf 100617059360903) (lf 7527091331768779194412) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 127555697705016) (lf 57729259987013) (lf 57729259987013)) (lf 62129722466349) (lf 1134993975838007326))) (node (node (node (lf 80396297311661228071944203) (lf 95667175669776) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 14161584277) (lf 747680004737122326) (lf 14161584277) (lf 14161584277)) (lf 2056427)) (node (node (lf 12147925139) (lf 9297978751853001097240) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 82471626866710) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 1107999865461932080) (lf 1827019) (lf 1827019)) (lf 3506487)) (node (node (lf 104464276177038) (lf 1008893185466564638) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592311) (lf 17181081620) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 8781713156148537688168) (lf 15369543845) (lf 15369543845)) (lf 3178869)) (node (node (lf 128105521160359) (lf 1135001672419491884) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 127556637229126) (lf 59928820162629) (lf 59928820162629)) (lf 61029808201775) (lf 918839882200670272))) (node (node (node (lf 11610988677) (lf 105562780467216) (lf 11610988677) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 123152819290184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 972867685371478052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304157438144)) (node (node (lf 84023517546404981246148614) (lf 10201186328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 972885277557686299) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 1153029269094957112) (lf 15101321431) (lf 15101321431)) (lf 3162439)) (node (node (lf 319523) (lf 8264952085320225423400) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 108862657576996) (lf 106115624304824) (lf 106115624304824)) (lf 16040911047) (lf 3506557)) (node (node (lf 26941055131685) (lf 918829989012013102) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 134154915053656) (lf 130305886822541) (lf 130305886822541)) (lf 62129454063665) (lf 13087146062))) (node (node (node (lf 96217938911367) (lf 9664593936) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 15033172046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1071947978161651750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522841)) (node (node (lf 6715326495144419672198) (lf 9297933719155262193694) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 9395634188) (lf 516147) (lf 516147)) (node (lf 140752589619408) (lf 8707836088069808390212) (lf 140752589619408) (lf 140752589619408)) (lf 3359063)) (node (node (lf 6641602578041397330052) (lf 1008898683024703528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 17181229094) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15638249640) (lf 878288798956634136)) (node (node (lf 1062952877763674252) (lf 8265060178308352278580) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523155985) (lf 7674485122781442850828) (lf 44535523155985) (lf 44535523155985)) (lf 16980549875) (lf 684626313029550096))))))
set_option maxRecDepth 524288 in
private def p21590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97a0bfc16502fd195e31d8656870b0dcc1c2454f806a153a6d7c0391b5d1d4e1b987528cf70f6c1c24395885e11ea100c0e1002107f60fe830b040102a6014815f01520e5433d4df9836637e2735c55f1b8939362c385ae8d9714dc72646998d961a62734c2970635399e2ae86129bf3057c10385d51bf11d463a885769c8f059c7234e3d8ac638f26d8c0391b6139960af820b03210dfe1b5837e8327057c0c9448382be120a731c0450991398601983989ca3148c2a185d50aed391e2b28e46821f162426440df8c9a16ba054c0a9021e037a23bc4771ca11b8e01b86e29cbf10ec2644e5d80663832347c68f04991cc62e086990d961cc2361c7630d860c1271dc5591c75396e0df857e9cb314b47244e578bda1852357c315042d1a3e357868e9cab15f428386129c9b0dcc72645a38b06168a371c559072d11ae14c831a855b0db414782ad0cee11ac3714e4d80363932729c3d50991394623884c89c9f156c2be4e4d87be0e120d3c167034d392e2ac85310af91cbe37185c10e1e1cba724c5870b65391e15081a69bb714b42bc46e182be154414781928cef057c2a981928a9f156c6ed403f8cee00fa1c6c36d0a9e11541c646978db61b82235c70f0d2d119e23584670991120e10381908903120425e84829b7b00e46de4e45885e11fa156c54f08b60e32155c2ab061e0ab23a1c15f0cf519e634987430cf11cb600281008cf7151c014819287230dd41c843958d2a1cb433d428580660e52141c28506120a0a721c4df09f1390607584e308fd38fe063844c9c7b11b41c84e3b8a6215e2083c323063e0c844cc4103820e00340814e3982ca00640bf4e37859a0ad416388b68b6f0b6416a88ae8b6b16dc28285b49c6b1d74350c73b0d4135be32e84fe8d4b1d846b786d70d4938ce0e6820e9c6314fc0c34e2f887e1322336c40b048219b2716c5870b8938ae1838e2989c205120d4c35306aa06a2713c5030a0a171260fc53707be16da5ffc40b083e105c5344bfd9a3a34642e68d1a82eb057400981e902e902365fe808d17fe025c60f4e258082020a711c04100c9186e31d865e8c2f185c287861a9c4332e465d85cd196d35d66ba84c89c3f030409a4e1d9c3a23940a8888a9c3b05240ab893e9c37059c2b281a8996b32f465b8627196938660a489209c2f055c4664e1582ae055452346c9860a1b5c36446bd8e961af2709c60d1181384622381349c1f140c2e24c0389c213e2046c091011a300a706c04101012ff60498099013a2ff20e9c16903a60042705c5550b8538261a6835e9c0f154c1c5c36d071538162af85c29c070db4016838c8e831cb43a04e0184ae0c6a6ffc093163d37f60b385610a3537ee2b085c28d671d0c3594df98aee06443a8c5c90e451abe3a886ae8dfb1b7c37e4df795de187c5784df587462a8a6f9c1d1042d358e31b8d628be3146c31e85f1099137c62aa857a82f305746d481789bdf0d041ad4ded912a15d446747498eb618c4337c66f0e9137ae19186448dbf1d4436f4de982ba05d2322c6370c89171e10b85c68c8718dc3214de78c6e0c9c3224de58aaa15e26f1c6030ca51c761a9871c9bc318042ff851a879b0ca42d08648878f0f1c25483cc86d3133c2cd8d6286cf0da418383669bbf16341dd4ddd808a0f44032467d8e9619f26edc167053e06fc0d3439786ea0e5a6ecc43d0991375e12e831a9bab095c1544dd3801e04021c9c3750725374621784c89b9f07440fc472b8ea21caa3a9c53f00420e1236ec70f0db91a1e3a986869b9b17b430c446f8566223a1c9c46f0725372e2ac8dc4872f11bc1cb468d815a0c6a335c66b0d19372602380809b8f0dd41c94dc586ea0e526e1c55f0ace08626dec3751b79370600780fe9b7f161c2e14dbd8ace0e526ddc167035136e605580fe9b6f0ce46a84db5819e03040084db38a2a18121ccc375073136c61ba8567073136be0b3856703511ca619783648deb1d8c37a46ff8e861ca232ac63b0ca91b6e3a986da8def1d8c37f46718ce21bda34ec7590d391c1e38d87068e0719bc3814dad8e0e1c6c35f4dab865e04da6d4c6dd0e1e1a2a6d3c33d026d36962fc83270c8d368e1958da181a204d2630c57302de31826cfc5870b61367635b874b0eb5366e0e882189b33155c2bc45818a0618522bfc57f0a0616026cbc50f0a2a170a6cac5030a0a170a6c9c55d0c2936462b9896e9b1f15542bf47398ce21ce26c6c1c512dd362e196835e9b130bb41af4d8785d235626c2c061026d360e0b4816b063536060e881fe9adb35b4431823d136135fe31d833b0b5a195a6bec5730bc935ee19f8d689af319d41ad4d7780fe05126bac0b302851ad63ac86b49ae70ddc1bc84c89ae316743ab4d6f8b3a07c26b6c23f049220b23abc637059617e41ad86450ceb357c367466d8c6e0ca42ce85e30e661cd433a866d0dea1d5c32484a51ab935ae19a80c502692496431814f124935a612782908e3b03a40a146d58a5e15e22e5c6850b931d4434740878b9214342e54085810a002c04346738ce61b52356c6730d59199e333871d0a011aae39d86aa8d4f1d8c3534d67815600426b2c42f0899358e2f186491ac31cd46afc7590ead1a063b186809abb12a41fa4d5b85ce3566195835e9aaf018c6aac339026d354e19e8d51818e04d26a7c2330b7a17926a6c3b707c1) (ReplayFast.packedGroup 6 0x2984433832f026a02dc6d58f1d136a3c342da8f2714cd3c3632c86531dba3c3452c808713ba027c2de806f04523092793c04b136a295419484cf0c921d743508f1b13ba3ca41a68f2706bd3ca62bf896f047615cc6654f2785620b841738a211de627f2792c29f006a36e234fc03503410ad6192824f056a05bc135869f03e9319e6338cd5030314e40c04f23879212bc2774f21847605bc0f6826d860609b278fc53d0a72195a78ec05b1b553c6e0e6822903e13c662d084cf0c953c5e19e86549e2b133c1e64f0f86423c3c367835b06020bfc0f8826f0d3f1adc34f4f0f8d3a1ad478741df8606077c1364f1387660f22788c4df09f93c3e0f8830304dd3c3622284fe8fff1ffc4934e7b869639ea779c5f91de53c2e170835e9e1315cc2f34f07849e0ae43414f05897e0f92781c6b91e0318343874d799af2191a77fc15314c13bf62cd835b0cea192277dcc7307853be62b986329de7093c341c3271de504f61a384db01ba183409e82910d7a1a0a409c53b07091ffe4098a3b1d9e36dc3ff4d4f87fa353a767c3391d9d3bde21880b49deb1374037813c9de314e40c248139de2204a779c26f0d6e1d6c3234ef1865a3542777c573048e179a776c17b04fd3bae1968edc9dd310bc23e4ee780b2369a770c4df093e13ea48ac05d0846029a461c3b307e9221621484fe9027204c468475f8ebe214e38584ee9027042c4298ee11025214e0a4886690270ce476787ff118624540a488528fff204c0a7814b0ffd204e442815510251c76270871c9dcb0cc476e4eb586aa3ad2771c5630721225644a8ee1865a3b3a76fc50d0af136766ce826e9db7357c36b48959b46225275fc04b1b55225644a8a310846225475f86590662194c32a85350b6614542c4850d0c76185437d8a8114ca2a1c1c8860d1db53b761a683649db70e2476d84f11a1b123c6864edb89f610e42644ebf884629dc75f8a909db303641484ebf9502272c50983b31d7d3b5e12786c29d7f0ca42d084cf07ee0cbc09b804b07921bc43ae85f90c951bee26f86fa9d6b01ec7144ded894213ea6a0c2ed06cd1bee24d84fa8347156c0d146ad8d5a1bea44ac34b112a13dc394489586963aa42118ebf1daa19646ac83f705c60b841ae8eb51d9e225424c8a5114ae26c45318137099e16841d9804b1da20f32639c6f30ebd22562da88b311aa22544748ded113e17e40b785a11a8231cc761c53d03013ad676a835d1d9e3ad275bc75b0cde18d275ac4231d7e3b5417086590b6a2f6475a8eb71dae3b0c5314ed78b422f6a76ac34b0e513b4e1dd84c89da31d7437883c89d9f016409b4ecd83f23b2e0ea85ae9d9311342248ec7803e1d2a762c5350c0a14542d74d5986960b6c6ac4ec38aea2612760c01d02fd3afe1a58eb91d513af62fc8bee9d77065c10b4eb985c215fa75bca510aea25ca75ac9510aea26c2759c0371b8d00ae759802d00562d02759cb7300522d1a758c8030fee01bc3f94d67805e359a757c55303213ab6056825e9cfb00c473e4305841e1aac1824eab806639aa38fc0310e3d3aa6197835e9d4f1b0c34d81f09bcb14c46f24dad9b5a117a74fc01d1d3d3a9627181448bdf17bc12f4e8d806a0a7c0d34d8b803a14f413e81848a8723741fd88e48a4b0d2c6c34469808a362a009c5250a861754746801288cb11a423284c89d4714fc33d4ea18a6219ee00d867a890715342414e9f838214cc74ec277030905de13381769b9700dc6e541778a5205da74dc55905093a660d5857e9d2f159c0d240138026078c6f44e958a7a0612749c5031b893a461998d809d1f039405a4e8d8d0e1c942bb4e8b897a13e2744c02d0aa6120a743c53f03093a1618881fe9d0714fc0c14e818d0e05da73fc6bb05211b962a9802d040e0fac3724e7d842a15846dd471f842a1c7a73dc2e306bd39e61a583609cef076428d4e758a1a16ba739c04302d139c61a783649cdf1554736c52d0af53956185813685330a640824df9840a06426f1c5310709369625f84fc9af70cbc09a4d77869e04fa3b1c25901691d662ab8e548dfb13840a04545877201221c5c5450715108637e84208dcb1b946ef474b8a6e0e1239dc04f00211c9e6ca8de48e43365c7334679866a04da038c0710cf20642372c6e50d32064238fc56103490da631b83688e37151c6fc467b86e619ea156c02d05590f3631b83cc8e3318ec6f1464b8c6e192a0bbc15d02ed0e061b583808e1f0acc6bd413d825604f20cac15f0329063e0af818e8323057c0c8470d86aa35da36bc6371b49191e31b86468c9318dc32446c18dae1b0233fc6d70cfd1c2e38d87188df31c6c37c46f38e361bca001c70f00051bc639d86f08dd31cec37446e78e961b9a35bc74b0d6d1b163ac86c48cd31d64334403f8eb200fa376c7590dd916163b1858489771d8c25d46b98ec61ae22c2c7270b09140639085008d8f1c7c28044bb8e1612ea362c70d09750c1636383048cd31b1418240038cd2000a721c55f072138c624d8e428cef00b433b428586ea0a120d4c1670351381e0b28e3082eb149c0ba4ddf805a381a6c5c3771bbd0e5e1a68d8a872700dc1c941db806e0e5a0b4c16903b506960b381a48347059c0d143bb86ee0eea0c3c165030d06160b28184830305940c0418382ca060a0d0c1670341194e31d86528ca318ec328425f82d6)) (q (ReplayFast.packedGroup 6 0x427ddc42f02093ee600280829f6f28bc4c1818b13d53eae7d589ae9db3183476c4fb58d96113a7d9c037020938d619481f11c6a192a776c2571dd907be02685a103dd03fe01780fe9f6312cc22f4faf869e05126c3c34f1b0d3eb6262844a9f5709ec35b4fa98d6e09ec32b4fa59f4a2e2a7d3c57319a13e965ac81af16d93e8e25f80510091069e74681a7027d3e861cf8bba9f3f050c01781449f3b389409f4f9b953a2a7c0dd8aa89f33062c1618c789f2f155c6ed4f958aae18522f2c5710bc93e4e2de8a7e9f230d346ad4f8f998e330c2e68cc49f1b017c0fc428381f20502065c0cb05053e2e2c881f09933164432681ed02da09fa0d1c1a319313e2600d844a824304840a14f878ae2179a7c2c6f3078d080607382009f0716740e681ec9f03038477b4f7f880a0e241f94f7d893a10bc71f4f7980fe3de27b3cf1518e63d9a7b6c14500823db245ec2d7057e22f27b3c4cf0b423d9a7bdc3410686240a73bc04b12d9238618a830b1ced222647080dd11113de603e80109eef050c6ba8104921f22f451580d7121d3dd639c86d29ee716744db4169876e0ee40b44f71826a3dc409b4e779b0639dc18d41a78062069a7b8c01700c93dbe09b8135002e388a7b6c143028a3dae01780829ed30f74215427184e20c6a7b3c04d1ecb0ffc7894f2b8672018c0ff4eed86a60c6a6d0c3351b4137e62cd8f2a94c707440fd4071804a01c2432c42f10c918e603c80a4859f0fec53141df859e077a199c3331dd9004e0db8012853302c414c4585804a37e2096c6390b0900fe096803e9d5f00b47574f25823e3c9271ec3751c791d5e1a78e288b830c8c3ab429587e217442a582090b061702139c539052902b613980ac9d0700847414f2d86623cb2703c0211c0d09b61a78a1e83d709b40f54f6389c237b27b0c7530d9607e27afc135026e01046da4f5d819e04e27adc2331bdd3aee1a88eba81d303a41a982a69eb30514083417b862a0c240bd81fa982f115460b4295803207dc0c34293852a0bfc14945ef8352050a056c0ad0bdd3d5e00a852b06fd2c7e5898b1503662c7a7aacb13035a2c4252dc499092e124c52d4f5388da185a3a8c0051b8906463a881909ea30f642d74089805e02227a7c0150a5637a27a6c3d90ea50fbe00c83ee9e97174c52b43ef8a7207dc0c14071841615341f780709e9300140444e9780723a5a358c6a10da50936358824c8d1f081c34784829e8f07042bf483d907a3d1c415822910b53d1e1128233106520f64138f47107936ce6d985b09e8f08fc41c4edf8a5a3b7c2d94f458b96120a13ec01d04f93d0e10186b304951c6e016871a9e63161c6fe42a185421852790c50d0b653c6629b83d907091ac634386b0834b156c0d24f0d878226e2784c5110a2e170a38cc3370e313bfe29b853508913b4635e86d09ae3011c02084c9061a04da6b6cda7002e1ada66fc0f501f2004213ec27d043d307e1b9837707c1298e2658f1281f70d4c27180fb0285294e2698a4494730d4c074813e946f138c0758140943f138c075814285fb0d4c07b813e83eb130c25f847e83df07d417e81ee90cb1274432477f82a61dfa4fdc39b17311a0e1d48bea820f249c341814b020e23424d9c44307c526c62c483ba935f0cf432949ad899e3b4478c41079e1a249c0838eff14752696367835a92db0c84112896c843f14f40c3421b843e0c4410d499d818e04ca4c8c3351e610f36265875f079925b60e681f0929b08ec78441078942031c08349258782337a432c0c70895041e0948d6b020d20b606286b6820f354c08347ff80b6369a35bc33d0269195619e8da707ba1952083cf0d020e28ea341cf0d1475077e2fc83290b3a19143ad875d0d6e1a84790410783be0b9415887ff020e1a0c53387ff136a249c1a1882d06b608dc4b7482d93fa1b3c6af85f91e32249450b8a508d071ffc493814f0686077c17282b11e1a2694083868312da21944d9835b0da61ce441684a11add20b61fb842314a6179a341c9a5020e0d6c36786d11abe19bc341894d132220b42b986d70bf218d42678487135a108c6b74683820e167432280c7094217d40998d6f08a2307c4fd41df9e1a249c3ff81df0686053c08389b10d0635b4421882d1ae22192341c10706860ac42508d6f07ee108c2da8a6713f626744c889ad135e093c2fc859b099e0ecc6f386830eba02dc378813300960f224fdc3f7047e16741ad86cf0da6357c39c86450bce189c66249b18ffe249c78681df020e0d0c158812b124a26c44fd8a63143e18dc1278f3f14a2108c02d8d6f024604ca50bc0c713eb016c09949a5847e09144a641df934a27d450b824f068e28dc51c859d0c6e0ca4158812b0bf2379c3aa875b0eba1b0c35b87390942072c0e681df04de35bc4e980b707ee04d42f183070b720874033813d146a137c32e84fa9e83137c24f84f89e7f17e42d08f190eae1d543ad86c30d6e077a79ec34d04313cee02581309e730d346c44861880e21824b6c57312d93c3679a8f0c834300c40d04f37839a01bc1074a538b3e294a79ac32f1aa13cce32d83669e63031409846ad80de0fd610786ad07e93cbe1a68d869e5b196432a4f0d8ffe249c53288d1029205347864f2b899e1922753c1cd1d4d318611d8c609e5306640cf82f49e1b3c3443389b51e3a3c9e2cf8a549e1b) (q (ReplayFast.packedGroup 6 0x110c1404f53861a0c4c27b835f0c353d462ef85d315a91d0e3a18a9a88db18f423647439ea21c8c2e49039153a410c0d5893b155e187c3138ab1154e3d4c14382a30e862a5a7a9c63d1ea6364c5518e8915593d4681c8a9d2086151c0d5863f098e130431d816520922a841b9853f1ea224ec55785210c3e189c2bb8ab1154e2acc2f88df5154a13dc7f690449ea318fc31d85df0bb62a947a88aaaa09340e454e904320922abc3138aa70c7a187c5588ab320960e7c551846d8ac611b4309504b835618f431d8e51155a19741708d92a09324ec81c50478c3e2fc2822ce071d47008418c830d1d4524ee31e863b04f224ea821d03903822aa281fc63f06320c4c2af85c79d56171a78cc5d10d1d3a8e7518f1903fd40f62998578a07340f481f8aa90a6615e454d8a9d06320c4c18b85570aaa0aa4558821920722ab27f5c63f0c7a0dd47f550418ab2071a81fd03715b940f62b581c6a07718fc70250398516081c4e85037861a0c4c31d8f9586be19723a0c63d1f291a563a08694a06b158c14250338a06184a818c63f0c7a05941b9853f0a3516162a981ad0b0a172c7a74eff86623bfa0c8c1b3005a0642817c1e51bd140b600583baa05700940d98205032130060f28c0090fb14ec6b2486d853e17ba435c86d10fa1684435486d8b3e16744365029865e04c2813c5550ac207120c8c547032140960a18106a04713841a7814282f314ac0bc4fe384f23f8a810cbc917c60e745dc43e980b60fa2701c5531c0536a600a8da8a03f152c333501d973a044c5a1501b89be3ba20bcc1790701406602e81fc82ef00540bb8da99b520e021b1c32b036a0d8a4a9c59f12a53bfe32c86529acb126c6b2410f9dfe16bc31f810ea02f0cc432c83649f0308fc1ad4f3f85660d6a3a6c7070e99321e2ac839098fb00c40d24c33817a3e02610c3291e7d07ae19281ea983706dc0d68c86946b28d45c44c0586820cfc4e84793829a1e4a47acbad07522f6212cc259183630cc1038c2084b3301447a8c7c817702ec12c501589ae134c49e428188820a02591c0931645404e26b881c873300dc1cc50118ace146a801cbad20062f62807cbd903662dda806cb8b17060e7c5c2500b89861132804c3370cad401e11389aa84ff08c411e898e836b0c3c183827e80cb003c0048064836306c40da5005975a400e1cf8bbca00321bc206886684b310cc12c4fff8a5e14cc13f4fa9866e3ea27f6c2e70cbd3e3633786328be720740ddc14d101102662f98099013a2bfa0d8c1b1036606ec5b741b196f206c45cf4e8f813a2f2a51acb77035a2d8a13ac4951469096612c8e8e84e309d41384c8b91220afc4494c5f97b22d8c0d78b76836b2db45c581b5170108de20683cc844708dc62f8f8d0446252a62fc98b12ae08e441c4c058412081464542379fda08da47ac20b198d208602d8136901b203447a823110152036112823d1019207e60281e918bd088e1118227104508de40f8827046e20827f6c23d0462090c4a44fb9892e18ca4d6c5a1065226b240fc2250456207a7c6c22d044620aa7b9c40f1f0d0836111820c9ebb3f2c36b4ef183fe0074778420d839a0832667cfdf199d3b1617183669b9b0d2c1b2490f9c723b04098429786360a5c10b46c98d92243a6cfc52d1b3d24ee29e86048bdb17b430285031b99222629c81868d9324ec444417d82fa3e32152c05f018604c212fc2a504bd17ce5838097170d161e0038fb88103001c002808084bf02c42f9825e81d303a419e85871aa2239a2c3c15502923b1452340e99eba291c0aa88e71b6e3d74523814f128205544738a8d04922a3c3f589c90b3a161c53f8f6714ea35ac50786c901d23fb42e04587951e2a344e4859d13d633542c38f9319b13d7679a88e702923b16325894082d71adc05c8ec5147103a651c816b01d1319e0618f7282d705ac63346758cea37ba633c30904b636147bc46c9941e260c4e4816f151a319c54742618672017c7ae41e1864a078413382610d91319e2ce8c669ffb012c6d346458b3a19127fdc20b190509be18f826e9ff316742e04fcd803a07e27b9c06102653b166b68f789ce30c8c32445298a5237a2711c01b1c4517c62b185f09c1f073419286688c970cbc73846458bf21912132c3270c9507b634e866904ca07b22c3cd9f0b0e383a696cd291d8a34b2539cf7314e6271c2cf8a8a9ee73f342cd8f729f9b3f344e2433b86760c6a074c19705ca03a27b2c1f90b0e31ce29c85ae8963003c006808287eb31cc7b2420f841e0fd435484b10cd13fde2b581c49feb065c7f9c3511b353fc632d8eea9e170d2c7854fef864e37e27f4cfe913d536261a78d889fdb0cfc51745fb869a3c2a1b0c34b05c20d822fbc5f70bf614027f5c5590a353fa67c98a8c8d931b243b086449b6714d46d9418583a236040fd80190a660612287c52f0af6143c3024fe78a6607f27f2c0211d0d3f8e00c8e949f570cdc7d583629fc328bc7efc60d15093f763068cc89fb70c840f84fd9843a08640188e0c9faf002c00280649fab185c6794fd3866e180c32b4fd1878e31cc78a4a198a1e15ea45ecfd1117a28627e8ca47057a239a7e7cdb902693f362d08a709f97129c22f4fc983ae014c2a2493b81b2035449d4fc78b3a38d27e2c03504353f0e0cd821a9f8314b42bd8fbf8a1a16c27dec0f701e6) (ReplayFast.packedGroup 6 0x29461ba837319fa34241cf8d248d07293c3418bb88f27008c18c830d03f51e061918df88eff1e4c3bf87808f2705643c94a4f86e6293c5e6839f1755293e1ba837319ea3e8468349df8de21c5a4bfc6ed059d25e62778edb0e250f8e02d83e292e70ff47894969845e3e924aac57319dd24ee19e86048fe30cf409c47e385b639e23d6cdf90b361d7437883c68f53198c0744333864635e20bdc17b06651d0e12b82db06960a9a398c3fb07991cbe5598d728e47355c2d8471b8fe21c6c3eb85a10f591c6e2cd859d0f510fbe1f78caa8dcb137c23e46778aba1f3a316c34f1d4918a60368c248c4b0d346f9461f89c213ea307c527205d17c60f28f4e8b0b07942c245a3842a020a2a5c355143d14862a585208aef078c6084567873a0e945d74179802a05e22aec37306ea1444284855d200a15e45ec455d8a1214441ba8567073a15722b3c5090a220dcc5d6837517520e942bc8bae8ac30eac5df455d875615e45df454786aa05122a0c3eb0fc5148601682070e62120a28fc5110a1215e20b0c16102c619a2263c22f1af911b62798d7287df332422d8c4685370a6c73443e18a063c821c5cbd916c606dc5c44387865e3b721bfcb8901222c72156c3290b3a133432442a9865e3d7a140c44b102611320ffc413080e293a0dec36706be0cc432d4195832a25fc2b88968832b15cc2ba8a5e82bf00541bf40238046057c0ff8ae707c240c40de8fe505022b6413c8aef0c4e18840ca42818c4a18b40cacaf10aae2ba2011c1bd07c23f9418683170502057c1f09031037a3f9413c80230aca06546fb81ff8a8e0f820cac3e12062008c2ad815f037a3a0c7518ae88047057c1f081bd1d063a8c011857f15d1008e49d81bd07c23f9413c83e1206215742ab856302be06f474180231d462b345718aef15862ba457685210e3506465658ad708aa2b3a0afc1bd07c23f940c8827902be2a8c5578feb08da2aa20c8c15f07c240c429f8373037a18fc26384c106260c5c0b28aa3153e3fac3a185f10abe2aa454d82a915620a2c0ca415f87ee18fc1f083730c7a14fc0c88dfd2062156c0af81bd15562a745548aad07de3d441f58a930136029c439419187c240c4011819106320c4c54e8a9b1552155410c8aad07d60e2a0c8c0230ac22a7454d8aad03661b920afc3e1206214fc0de81650b462aa42ec819102be2a8a0c8ca9d15520c6418987430abe2a6c556821903663fb20afc1bd07c23a0c2c88319061a07fc01183730a7e40c42d18aa90bb2147c2b38041153a150431d83870c3e2a6c30781b3032215742bb820315621c8c156815f152e01747b5461f8b462aa42ec81bd07c23a0c2c88319061a07fc818853f06e618fc31e8dfd0aca2ab455883eb12f23e6c7f189548acf2a74554863f063218f41898a9520562a6c2b38dfd15462ab410e861f2071168e1f090310a82008c2b58feb0aaa156c2d1860e8c3f0fb41f58aba8c1f2a8c54e8aad1536160c1f582070e5e377a2d1c5dd0b9e2b442aa8ad48b2b00bc706453d8b9e168a1f0c59514d61654551862907ee0f8429e8677155514f630783750c7e18f40b28aa9155a157c28d853d155e11b630f8627156211b4553460f953a18a455083bf1552173c2dc83f707c206f418c831314a2277c4b9860f04323e6c0198e47127724ec4aa8ab08c1f25cc2dc83190626087474b89df0412183a535cfeb1545294610182071d2e2a6a4edc1b3153516562ca86298c522a9236fc63f1c15165631f85951c16165455086df077e18a41f086770ac22bd236fc62907c2008c33b86df15ea2b442ee8a508dbf16542b0c6df0c7e0c6418985c3010e158410b46df837a1c7c54d8fad03662a72307cab9156e06cc55a45958b2a18a455083e10cee2be41df8ad50bba29da2cac62907c22a842ca83eb0046183c33b8f4b15e919de31f863b18e516561f5863f0c7a059429985950fc6146a2cac53307d618fc31d855b0b5e183c18c831304321652307c3bf0b9e29aa2cacac715a6175c10389e08717081c4ed4027804e0fb41c5415f8dbe17241b6815f0cee380c3078667131216544bb46298c52121c2628d8b08912b2622a8ac88c534124579904315ba18a456d4adda0862bcc8248add20923d4a56ec62915b9410e8218aa895e7412c57942a18c7a15941505049a092412e81f8ab2a093131449d8448a08b0024002829f02092bce6c58af29f5b008c0de896e9d3b007474e4d8b837a362c7d64a6594b216f45325043837a15fa81fc4f7207d008e0de857f004540fe31d865a87c306f426383e307de0f82011c02315514046551839f154137d66fa8aa48047008c6fa903f073e4044550503f80462a8a81cc20913c140de2eb820707d627827f6c20712b1008e0b28023154214fc26083750c7e131c2f88ab11fd62aa47f690118a8e2a927f6c3ad1d272a9c22089558c3e2aba2a3c1bd1d463a0a011cfed02ca008c3a183ab153618f431f83750a36157c26084c70be22ac455381bd06260c5c1c98a97055e0a3c0cacaad15360c641898219153a06cc4aa40239fda0eac29e85390a06148c1b582851d26008c01b8039152e2a6c5538aab155e2a542a3903f155a160c105819508da2ac20cac15f0bd60a3c280869903293fb65548feb82ca14cc7f54955840e25523a1c63f0c7a0dd480841bd8e8606f481b8ab28503)))) (q (q (ReplayFast.packedGroup 6 0x42014c0290dc125e6266849509aa10044bc4a9996ce2f940d78b7a95270cd44104a658b3a101c2668d6282430d5427081210c3d0bfe16583230b82379c17f8d9c94bf0b2c199447f885e126c23f4451803a1142528cdbd038d284628a85b2940714fc74e424d8c1e079412648d38b423f423a4c4cd0bf21d2436b47df85a217e475b857c8f470cf432b479985c6185a13cc2791d291dfe004800502091c6e1d48fa08a1708a4285439589360e521bcc3790f310cee1a587de86230c4419d43d787ae1dfa0f6c32503d907860f481e08db73e7c7bb46458c6e308214bc351052d15f619286448a2f08fc7fc4513858a3b6226cc4d91efd142e1948f8284e3008c138433b86321b6a145c71b1876081464741ad8c760cea0b3c3390a2d05960d685130a16059c0b2828b0f4506b60d5857d035a059c0b28fa4835b144c0d5850b0af6059446981ad10d5234e0b2816716ae059c54a43ed96b606b45b7426f8566093c137427b84f60bca013c3ed004d230e249860d0c610a2e2bc81c48513230c144828b18810a26147828918f1230e64e828918991c6e2dc871b0412081c60e4873886e394a2bec5130a1615f2435c1b316c91d863b0811902362cba3b0cb9d022e2cda339c673166e04345a546738232044c59343018eba1d8435086731fb60c041ad4863861a04d21bcc63b067a360a12ec35103a2087419c831b04b609741bc805100be0042430c3fd118520d62ac8e609067106c43088628837106c20c840110e520be435882f1066166c41a454389ca234c2a188d491a7101c20988d29403159c5d449db869e405a4ccc0dd057218341a38d688fd7002c00287ea93270e24686496f8b5a3caa3c2c4e10f0925ae1aa8e2892770d5403d813e91c30d54146488f844a37ba3f5c4e1040201dc0a047cf865e04dc3e781348faf05147cf863e8f9f408c3e0875686f3074410b8d8106f207e23e4c4e10e190a362708e2906e6050a144c28d05123202145cc4d051630fa2d1c0310b451f06020801706e51ef60a28307026d1e66270833d026a04dc6b68e29028601041b9478d8066371a3c3cb2317a90e5626f83948f0b108c27e477f8b121dee02283ba86e70dcc6b342a986e60aa23a0c3731f7908061b9820082d70dcc0b5473b86e63de236dc37311c118fe1b98f5e8b8f0dcc66f452386e636d20e9c37303a5146e1b98de088430dcc28d401186e60042150c36d203d08866e2850d0775009e1d18421004d064632d80e882bf057c0c889930b36265a0c8c5a10b3a28020afca031332167c50840138c762acc009830d06263e52009c01303222aa2009c15f03222a74009903b06320c4c10c89db00462a6c0e28aad0baa3fb20afcab30442057c551903f074a2a9a0afca9d0026276c0c8852280272a741508dbd1562171c0118a9909820c4c8128f59053e39f45568013152618fc0af86cb154118fe0118319061a07ec3a089b48b8f2a8c80883a51d25148e0118d8c84432a74110852303221b6c2e38aa91bea26d22e3c5230c7e18ec2e387408db708840c886db0e761d060118a9903ca2aaa39dcaa51552008c2918a99036e177c4a88dbd03891c960118a988db7148c31f863b0b8f14dc2d8452380460c6418681f90d96297a110c19115520884552415f82be2ab2110c19115420ea431f822102be37ec556415f80462a640db852302be3942110c3a9004607141108ac1036e25ba110c3a90bbe06cc4b5415f8e4a1b6c0af41919cb6008c31f8319061a0c4c0c885590b8e3a6c2bc82210a5a07ec54e802315362a64556873b1555171e2ac85c68e77079410385d11319186e0f28f1883232acc30d81908dbf06b454d461ba07e2a8c18c83130dbe08645528a9b153a40dc55641918c7e382c559861b1546130418c8aad06260864262847b0e5a0644397ca7b13ce16f4543419183220e244f1820715922b12396ca6513b9186e26084c50e821cb4151847d0e5a1d042bf82e10936186a396c63d0aae184a33bc0af1aea15761838134889310bc24d84488a3300847418e911d0d14261b980550e75103620688930596223a206c2d105ae25721bcc3730a723cc21bbc0090e5907fe1de840d07f607fc52b43739b420dcc28485191aa224ec1bc437386ee1dec1b987c902aa1e32288c2490bcd11b627183e286ef1f3c2ae87eb0cee0ddc31d846d0f310dde2ae87eb0cee1444284857906e6197439784f109c229443c3840306ee0fe43eb455d86e613943c2855d09461dfc2718a9f0e5d1e161b987bd02b21e123ccca6b0ced1e1e1b987c10f0e052c3cc4a9f86e6198a527c591059d1f7e16d8dd48e3730a47fd8cd88b5f0d346cd420b984e32041058cd68a2f01640fc43758cb6192a1b9c3750a2e0dca2a0c4cd0a3f1b5c245875e86e70dcc21645179e3a0dd41b9842486eb1f3c28f8a4f06e61fac20084190fbd0a6e1978e7a8423084414d43739e12145c28483750cee0dcc32c84f309ee16bc2d88c1f0e3635cc5728af90a822baa2d7c32d0cee0dcc27986590a2e142454f8d570b5d2a7e6b98a5f8632297a54bc3a317510dce33b85110a1215e439784f109c20dcc08347238e4616ba341c35302850dce1b98682952b06b40db8b788fc70cac3f1437986e60de4063844e8a8f0cb46c443e380f6151a1bbc37706e60f8a535c9af088a1ada52fc02303f5) (q (ReplayFast.packedGroup 6 0x287a22ec4e30e06050432487bc866710bc3018fd301a23ed433c40d3851e1fa406983330fde117437386748e63138c316834f1b4e1adc0b281428dcf3cd43c5814d07961e8233ac45d0f8e056c0a981590ef20cf43be8da7009e35b435b84e30b8e1e2c0a080770d2d192602785c688bb034c3f2433386661f921d7c4d50e610cce1d7845d0f421334199877902b61f1c13681570f150cce07d87bb09c60f8c3d9834507961f1c15f8ecf1b421ec43dc82250bf20cca22ec153029a1f1c79a878a8797138c26843c79e2a089433a40bf886603d405f87628273101c27740d381a60f1c1e58d530c9211740638f350272134c3b7876b0dce0dac1b784ef079a1c4c3b687668edf134c22e836b06de056c3df841509de0f3438987a70edb1bb419c8f3b078904e679a80c70c92117414787730fa60a3c3e181390eda16846db87aa8edb0dac1b787d51ce104e6147804b009a04e419c87aa8dcf0fec3b646498eee031c14787e702b635ec3e243cb878e034c1478f351aa636dc6a8899d06120c1c02a804f0eca0f2c22e87d909961f9a22ec28f099a133c3e943cb80960a3c1b5837106de11743f387d30f3a1eac31b812b09b6168425d86eb07951176025837106de134c373812b08ba18dc0a984bb0dd619223b4c0e301da1422373c6e70f3d1d966198703040204fa373c04b00b21f6c3d8836b06de1f72324c36b06de1e9c32487be878f034c50b83c681cf04dc1838703027e1ef407386e704011c0e03b8073002111760a987c487e70d54370813e878f034c79a828f0fd21f1c0ad877881a7034c3c543b186da0d4c09f814501e612fc2848aa50e090db603b82fc81a70ec41d780d302b21f1a069c32f026a035c269836b06de117478e80d30f2a132c6d5804b07e60f1c27740d381a60db46bb445d81a6035c1b68d7702ae1d921e3c9df07890db6154803306d60db45d4844317790ec61d7814d06da0dc4269845d0e061c543808d5f0dda055c0ac83b10f8e0f1c78e8778878f1f6c6d3804b0d6e0cf41b6837109a6117438086ed06d60dbc26583cb0b22195c708844515c22b7c1e343b186d60dbc1d8879f0f221d942668f1d1d9e36ac3ca878f009619262d083ca8763134c1d887c50ed236842668ecf0f6a13bc3d3832707ee3c5432487bf0b22208402d8671060e3c140a243b189a60ec43b784ee8763132c26683b08edf36ac1978e1f07ee1de4284874d80ee0292382c52302651bbe33080e88dcf12fc552467180ee1eba268c32f069e1f3a1f9c28f0f3a0fec3cb43af8fd20a3e1d787c70dce3cd46d0828f0cb21fb43f787d10f161f343dc848f05a215c42fc84db15661d3431a428f9e6a0cbc1b6836f051e13ec27f87d10f161f3426883f709222acc3f087050ce20fcc0378edd0f650a3e6d08f351af60a3c1b5836d088a29ac22187d10f161ee43f780d70bf2315c7598cfa8dcf0a3c3f246c5891e041a1d8c7d91e3a1dda147c49b076102a614780a88763137c36284f90ede1e243ed8dab00961d041fb87ef0fda0dac26788d3020e166c3d6832707621e94767877887870dac1b784cf1df63c521d8c57108220dac1b6836f07861bbc37383b08f13196427d476f875e1f1a362c4df09f20ebc3e3801309be36ac1e88dd0878f0dc41b686c4875f0ebc3ed83c70fda1f342b88357142e354c250865d1ec61bec3c4848f0edd0f1e6ab87ed0f9a15c43c584990f6236843dc87df0fde1ffc1e3479b93ea016c4d9476f8f36053c3b747a59b421e923d7c0730a4627d23c4c36b06da34cc6878e3b1a0111fe26f847e8eeb180c6bf46e980261322351c3911b8e140c00283848c0340d423e451186723554028813500be1f5a1d7c3af0fd90f1e0aa8778875f1f2c3ba83af0d460f1c0a58788878f1f341d787cb0eea1a8c2b883431ad61edc1658db70f5e167c11f8a9f1eea179a1d7c7cb0f9a1a8c1a183bd06d60db42b883c70b22167c3d18fd30f6218043dc8ecf04c20c7c1658779070a09241ad86d30dd20ebc24784990fca21943c543c78f960dac28887350dda0f1a288c7cd0ae21f2c7b98511047e1de476787b0878f3ff41e3477586d60dbc55b46a39576369c02587a106f20d541de86a31d9e1dd421480870fc21ecc11985bd19751a8e1b587cd0f661ec4207859f06423c6c7c286a295771fbc1b5836f0b36133c1918df90eba1bc43e583c28efb35443be47cb881e0ff43e54ab78646133c55b4ab985f6144a55bc59b1df637e2362c6c50e0211723eecf150b421f563ae86f107951f463a087a089fb138427e47758fa21dd43ea840b0ed51dd61ff83fd0ee91f463e887dd082e1db255ac7db142e1de2559c37106da035c22e4ab1956201b40348936956327840358904955f17d431a444f8a46113a362c36f06e21b12556c2bf058a0ae44574aa58a1239540244697817214221c6c02d073a0e3434b8f569543138439d8142953f0c847c046778cee132254dc45908aa313a470c01100a204da3e0c07b043508166278c5308aa31420c7c205004a063a0b2c1650f811fae0b287ea8faf0594470428d82ca0a3212ec16504b91f3e0b287d68e8305943e7450982ca14221b9c16506e50aa60b282a88e7705943a0420182ca08020b5c16502d51b860b2873a8c7f059431f45c782ca171a291c1650a45146e0b2851a88430594210401182ca) (ReplayFast.packedGroup 6 0x1bce24b8ecf0f8d17ce2728e1d0f85125e05f83cb029a055c2f98ab7128a3b9c480859f1b4e012c20984970de61cf42f189388de7132c38586f31e452ade0a689450826251c767890106d216f449c4ab582ae20fa3e3c7c70be52ace0b7889894cb16845484a55865e01640b38ef1205128ae0e68ed6934307341148fc692df251c78a89009253166c2cf88a091ff166c2cf88fe9187166c2cf89a0911f053448347f38826105440245e387fa178a0e9c7f3145501260e9804890673d5458a48078bba24a2322c33912dd106e20d8832843f006410f445183a23aea0fcc39703a20d3419681f883c318dc0f0440185961912180c32106010b1616288c283ff0d041a18906817f07fc53681ff017e100452a41ff83fe02fa02bc05703fa1d4c22847f7844a227a2f1c5bd0b3e178a2e3c5c702851fb6190888e817f1fb40a98159111a1fb40ad815909ca03ec53287f7017e1f54179865f19ce1fee271842f019a35c403b809f0e091fde31687f70ff61fd44008807057e0f1a532c4e51012299422e43c786460f1a1b4c32904520da2066c4e30c9201543de40bf89c602fc0668055009e1c0c2e38140819b138c05f80cd155b1c0c3de4aa5919a2a860a689208fdb1fb4466814d14be24842728a648fdb297c5508a3f14861fb452684d5079a3b3c4d540cd866a03340984aa1919a297c0a6845d1241178e11485e288bb138c31d8f171b4e35b41eb867708b9299632f833d1ada387c22e4a5f9c2e217a52bc9cb0b3627323f8ca77055a29e213fc27f200e27620c3c187003a00643f84a2b907e2074037887488f7156423d45cb8b962d82508c32d1e15277e3a98f6103f526ce1b785788b97306c63d81af196d09c62e5860e84bb18940cf825c83f309c40fc49918a5a3f9a2c0c5070b0125be70f8170892f125c44641c79b7a41040e3903d03851fce4b780690fe525be49c806d120d25b62818e74926738844948d210baa349a494c5d10bb6348a47dcecd03f9236e6d78e1b0901221e26684cb11ad21ae455806900da221a430cfa5152a21ac5ab41b3961606cc57e4819970e2dd40d98bcc809300440b880488fe701ac4f147ef87562eaa3f6c49711991fa6115883e8fcf10bc23d80371c891f961248231048625623f0c40110cd180607584e30c02390220dc4090836107c52b47dd805e36e23edc339026916362c687d9808e0eea3eac7d9155a1f523eccaad05ae0b2c45647d5916e0b444f847d3858a258a3e8c4970fe51f3e26a88748f9b05c46aa45ab90ca204c7be45a78b56169c21047cb979a1c6c5d5417d84421322077c1d101dd003e00784331da503be19c817c81cb03bc072417180a205c20d6c25b035914561dd85150a1a18523e2c4e306aa05140a180f50dc1039607280108f8720640a688048c5b18b43e287c30be51f1e0a8888c8f8b05440ab862d111a1f0e79a862d0f861f140a9881c8f8b217c3e1c62d02a2056c490462d89c60ce4316835503a205140a1807d0b8e017c7e681308f6f07e40fe852d1d9518b63db84e3069e050c07a862d069e3e7c19c8083000e23823dfc5bd11bd1ede3db836b0f77217c3dcc15910111ede0ad836b1c2d1ed601980108cd719ac28046c78d8e1eba3d9c31b015b02b475687a30a0e284210fc21f04e61e8a3d8c087171d1ebe2fb8877148a05546a988e28f5b0d541bc47ab8b3e25b2058c0b1042d05ce12d82ae82e3017c008400382e205cc00145a98b7a38ca2d2c5a90b4a10823d3c4d500da16f443047a5869a1e8632d87288f3f3f7c515479d86aa074419c82a50f1e0fcc37082011f4605123c7c0b9026917de2fb8a888f1713d437445f78d8e29142fb878f0f3e21dc3c587a10f3a21da3d0c4e106aa05140a1807d18ce08023c5c78b1b6e1e823c5c5110f151e860a7893312523d9c47d479f948a1e3c2fb88770f2e1e760a7893c8f2f13846a8899d060e3db23cac2bf1eb51e4621484fc8f1f1b1c5428a4502b621da152c33905491e2e53d89c31ece29ba363cf350bed000e00186c68f070d3c754430589720c122fbc5f711c518f631e8dd68ec70d0c49e45f78ec6055443b40d381a617da363c0d30d8d140606985008ccf034c333400381a6000a3bec3390ce91d8e3b188e288d70d3419681d108d60e5a3bcc1cd044e07c23b1c7630ee721dc0a4893c8ec71dcc3b14777866a19d23b9c741148919b62de806d0cd907b66af86371ce237ac25581ec8edf1b847e447638ec62a123b6c4d511b51dae1948a648ecf01fc31f47659b56361470f80530e760fca3b1c87702ae238a375c5f914bd19d609b8135002e17961a98aa1008238a2273c6b702ca369a25dc34b05c23aa224ac4190bc902c6058803502090f160e8896e851f16f41a48f3681a70a3c06987e887870dbc2bd437180a60184008436f8a5e14b43d1436b9aa20c1c50f40d386d6034c1b78d530fdd0dae069836b06df125c24a878286d7034c1b58f35156a056c3e3436b89da139c266863706d60dc41b783c309761bac1e243c389da0f0c0958db71e6a19d40ad87a6878b0f14025899c8ceb36dc6a8899d0ece19d43c746e79aa2267433ac309060e0154027876481cf27d402d8c670172039a062c0c50176264428480ef0249180e3018a37018602e4381464989c610bc0a081450f7a171c1898e62878716841e146038aba))) (q (ReplayFast.packedGroup 6 0x17fc32c871913b63cb46d586c703de3bac2d28645202e0d9c04380850696185c17a819d101223ac46088ab0c1a08d410541ef8cb20cc476e81ef11d5078602688e70e823b3c47588d9060223b445188df099e0ca46fc875d0de23afc0f041ef83de19f2180c8c7111a07be45185c711550786494897282db10bc24d84e10e1a25ac03e87c50a463e24382404d91b22334473804d11d605b40f08511115507860b688df067219d446082bf03c23d6c18f889083c31b4c39c863f1a9d06e63068cd682db2334446814f1d9e2022026c8e70fee178c0f0804d11aa201444f8f6711b901362f1804d1136142c462404d91b2178c45183231bf21d7439c86a10b361fd440185e70ad6202402681ef060205b40dc82b1039222620f0c8e70fee178c75a81e1119222a43588eb511520d0446a889f0b42133c19a41e191ce1fdc75a85e303c2231444d85091149078646c88e70fee178c32085b511460c8c6fc875d0e721a842cd8eb5010e22ac1a083c70f7e2bdc0f045e391d6236447688cd0f5a228c2cf88ab06820de46d3835300960c844558f1b0d3a1b3c39a8a9f0bc61c3a356c6ad1e35142e32087fc866b1bac73888b30eba0cd43508e77026d142678a875d0e7214220f0cf1b0a16178c02581e1026e0cd445847f791b2223447588cd11460d0c3fb88919b4222d23fbc3210b3e08fc165835b0da61ce47b981068d631ac43fb88c88d6308cc114889a8d5b1ac43f645c788de237a26ec4e30b8d11be1fe84dd0d590b1e2678ef285770b1c15d846e858f224416388ac92cb07dc0e2490d8616075c7b8488f911e0e42463c6591dc91fd611f82490fe922e614280a4911f1e343a441ad83a20d440d6481b8f7e22aa401c3fd082e200a3f8ca0120051d262af8dbd04351c3e45c82bf118d19f63a0888c8c7f15c446845098bc6231a135ced10e1d087e306874883e307c410f8159147d087e6d081f1017e055c437814d12620db476789b9140a0c9451382b7049e29bc269848d14ee29b420385091b4e087c35b80b71ada0364197860d0c7e13bc2538e1f135a117c38187010dee35dc35a8745006a09ac7dc816f0ad607144bb463f856e036424687150cfa0472284ca790fe213343af43b181b2035c486436d86da0ec4039863f0e0a148c18480550a121cec77b41f38d4207ca407c2bd0525184613f883c86eb036406b880e83e305640f8837502ae217a1bac1f102ae02fc1ba85b79b4221321bac6c709a61234265900109de1c5433787131abe1bb443f84e50dae0b444408da706ea012c41284bb10ea10ac4288617059e18342db8cbe89a318344b243758e2a369c025866f0e261bb424685730c6a17d43d18591059e21d20f8c0bf03e2294c5228a4b091a290c265841309de1c4c3768ecf1356167c1e682cf1ffa29320f8c0bf03e21844767888f09a61234265881b082613bc38a866f0e261bb438886f706ea369c02584d10b3e0b3c1e48a290966253606c860d08bd13464e084d113450dd627283749037123426984cb14622a044e583fb075e13bc54887130e2a369c376866f1035223e76784e511962a1c4e1859f14f6279c2f18dab0e6a012c4bf461186da26b20f8c4cb017e139480a8611129a104c561848d09de1c4438986f70dda357c0f88ac1029a244c480896f01b2167c6d3804b079218347d841f1a02a132c308894d08262b0c24684ef0e26357c34e87110d72223c0a68913068a3b3c56289011b4e167c0e6822900962ae40f8461189ca292425d894d202a104c2658ac3091a13bc38b8739029a240430888f2958b05344b74ac3829a24f255dcac50e2d29261a58aba929b05344a248cb80f62ada40dc04b09a30b3c2c887a30bea0b121f1c60d122503f606c80d7122502fe07e88d9017e03f40ab83e308da21ba1f1c0fd029a24c207ec0fd09a20f8c05f881b0f8a232c4048f671ada23b2465c4d111bd206e31688a28ffb231c3fe8f6711951eee2cf8a4889a303f4271815707c613443dd48158b3e1f462158d2887c703f427183e3017d03f63e880fd11191f460a980fd119a03f43e380bf102a03f47738da70096228c47584130b3e206c37687d0903723ac77388a30e6a253444c84bb066520560a980fd158623323d0c34d09ca1e82405c23b02de318a3e8c2cf11bd17ce47e85a1128503f607e85f3029a18b40ab880b0b3e104c80984cb0fa20f34277881b0e26369c376804b059e20524dfc9bf0b3626f2564c3511c012a8634688e081fb056407e8aa0958f39642d981d904312abe06780c100eb01d403c80108b6f16442ed8aaf0f45103620682cd0b6d03f605f84e5158203f456183339b4e0d34754833305ea087c56340fd81fa02fa563c34d1d5226b479480790436085c81381d90b852b1639c894c958713943d280be95830d3455dc7291dce196a55bc425014918462cf894c81fb0d344d6819f01fa01e410b821b062a076415786110b8529560e88a54935b0cbc6d58e1f0a1107e602c81f88f8717e4783476b8b7a08a43b546f39d6e1b5a24bc04b0bf207341148e34841b17e44d6418b868a062a05fc497017e23640a683cb1261062e0c5820c892f02fc24b88ab029a0f2c4834497817e0f2c24b88eb0826223426b87c70de63b9c45188df0d5b08a40e68349076616f435646f3892e23ac20988ed0de60da645187bf06d1) (q (ReplayFast.packedGroup 6 0x1cce0358a408e3320447b389188e1f054442b46f9923e054442e46af89a6135c48d44898b421eea0e7c153039e12220dbc1b71799135619f8f3e896b167453c41cf82a60ecc14884e51aa619842da81cf128a08fc2ce8cd4839f073c4974291942e12d435783b3052112d61d981530523285c37c40e38256037414840bd81c602f2244c3b312010f367c687368273135409c43b387660f3479a84b50912056c52544b582b626aa244c41f1e6a13946a986610b6a1b9c40a815b147d0f361d986e71aa620bc79a84e50cc216d480087d087671b9c2728d531e6a02d432d8611085a0f32106c3b304190ab624482ac85230d1412784d30572122c3068525052212d46d6470d9e061b320b5c8530d7d03860b580b598ce02d4070876f040102d61aa83f3028602e43c784bd016905ae1aa863b0d6e05ac19e8f7103ae1eca180c6ed149d09be0e68225063e0acc18087ed04de1b3c2fa869d1f161e8a10fc48b0572087a385ca4d1486292c3b589aa839f250c48f859f039d1be6490815b10391b5e0f8888c8d6323a445088970d5a235a357c15110bd1ab62cf8413157613ba350ca5713711a5600d88128cfb00bc7e24671847e08ec4114669882623aa31fcd4d0b85159e2cd89728077066401d4561a0061fc42b38560816302c418d46039b8639822dbc23d12a10c466d88311043510563f9841510010c567c783150ba2175469743159a6a176c69840b1862a02c2188c2171b2e36542af83108b53054c466457b90d63ac22a3c9390b7a251220cc165024d0fee40e815711190f3620d8cc0855b133415684190ebd062e1e6818b07f6273c6c389d887f7062c1fd857b139d0fee0c58ab5115506f611485a8831736843348087037a09b45048a13141616f40c5899b065a151c73d896113e6185c11781b88317282450985bd080e13541368a0b0ed62854198848b1b12258426387330e7a1a9c2fe818b00ce28e44f941bd837a19a46d08f1d07f5028e33880a2837b18fc6db85b70cd23684301863f04da1394363864b0cb61adc6d3848b04da0d3c0de8799023e048c7ce8d7700660fba334cda1079a27e2280c6990a0118fe6d0884d02ae22d2301c235044e265a300c2c31df109d624582748bff183442845fd8e161be46ae84ee8bc71834514454f8b7a290a1e6cda10a9e178c2fe8a091aa60f322fec54f01ce178e6d0815911690fee0f888b4879b180c26a8a051416285476783fb13360f3424489fc8af72a4c2bd45c789a61db2064ca830b7a2a4205dc0bb019216ee07581248af707c4455454f9b42056c426453589161eba20ac41f082a2352292c24f068a383c73f450b8bf218c43a287470dee357c7ae450986923bd219dc05b014d09ee71c827a819b19c406641ed83da1b3a0d3c33b034d02d618480b487870024002810886770cec3f78bcc86770e9c1d68bae85d300bc6e9808885b72f345e583a51775069e47a8bca803f007c1c241a3800e3d2205dca3701761c0a056cee701590676333873f0bf9060619b8c9881ab1d246e240bd84b602f477b40ad951a27240d1819d01aa0cc40568f391e5e283c0c0857f0a6a3b0c32b4181830215fc63041a3833a035419880ad1e72260a06ac9c913d603540ce80ad034e0ba42928229130628bc2b98f990586068a0d3c9c9141e03544c1808708ba061c0f040d5815a20b40ce8331015a0bb4785808708ba272450789eb145e08a415c8c9a815b067419880ad01aa0d3c6ad81a71c1211b449d8d5905b6260c30b89c9145e08ec2b98cce86671a542fe42db9b1e153c3e041a7833a02b406a834f1ab60cc4043845d05b60d7c4e489831f6e08ec2b98c7f199a156c0d342db833a0354056834f1ab60cc416d81cb08ba021c473833b130503560ce8333015a35647c883311c123c7435b8fa911ce09dc1f083c3139225044c18a2f01aa08ec2b98c491e4a3e92199c9c9033a3c7419943f5974604445a8433b85b22552199c5091281072e16d82571ffe15ec7278557067502b60ce8f1d1392142c4658a0f0c760674198850b069a1adc2dd80ad0636072c4738941145e0fd41998a848b7706741988f0b0a160d340c38a0f130629d429a823b02de167c1b78e4f158e318a29aca0f18c2260a285c9c908ba021c4f58229171d14264f58a7f08de29d222fc2291d4d078611d81e087eb0d1c09584db064a093c1fa445d9f2627aa1fac60d01b2124c28986bb0d7e19a438384b508bd06760ce8a4684f7381c0c083e6833b0cf44108a7506ae198c1de819d0a120fd478b89af07c2395c4d78357021622f44a0845d0d6e111413d8cf319da124c3cf450993922a342cf83570cc60fd41de819d05ae08fc31d833d1e2e26bc35b8da70bea14d405b804b0b66105c787858b06da240c5648908882f0c8435643f586ae0ef40a5819c878f1abc1574187867a3c7c0c343358c0228da180c6b50d9e1fb2152c323056607b44d2420b86720a9402c8131014202e403a41e182de31920ceca471d9e06742da8a73151a19844e481cf847e33520cecd53009904b61da85bb0b26073c096404d91ce01340f088d91b56012c0ce86fb1b4219644758809116a23b446f859b1fde133c1fa41ef962e02445c1419d91b223ac0ce85f70cfa368440488ed116a166c26784170dae1d543ae86b90e72266477788c1097622620cec8d91dfe) (ReplayFast.packedGroup 6 0x2f46a9823100061c7404384530c2e28cc06481b8817b01a405e815681b719747b140bd80061c7422986170e82101c5c98235149501be2cf841680db02fc3d4406982ae114c05f80e9010e3fa4331829b0c2e05445fa403f80ce06f2001c03f000601a40ff80e3064e0b2c6db880d0dd60d6c25486cd0dea074c49c84d9124d00fe40e800380d2053c0348db706ae20f400180e300d207fc2508db705960c9c31b86eb06b620dc26786cd10de02f411b4003817e01a407183271ef6000c481881704620b2c3758def09521b3437a8923126a01b426c400380d2053c05f80e300d23dec09583270c6e20ec3b885f9059621c40378db7133a20c402581cd044a1fb437585c10d9a1b3c25485970d021a9c361869d0d6a00fc2848e3304a609440f580db0b7e000a05ec99d018e02f41b880ed0249054605f8fe080d33cd4034818b01c6275c3208db70c22262c2ce857d0eba1ce42508d6f13a60fdc7c340699e6a01a40dd80e3123a36dc47b866d123101a679a81bb00d236dc3088150839f16742cd89a6837720fc79a80e3064e216c6db899d0c2220ac02581cd0d4a15f20c5c0bf01c619040c880bf1e6a21620b5c0bf13d5056e0a7894082b302fc43d40e39aa6251c0ab814f01c5055e6a9888082a72a0443a841d14b105465258085010e153c612414d817e29fa071cf350e69033652380bf82a2053407181bb017e05640a9888d019a238a0a8c14d017e05640b5414d817e056c0dd87b8817f02fc0a681510c821e820a8c14d043e0a4c2368a45017e073c0f88d57149626ac1568a3a829b0b3c05f81bb02a210640ab88750fc20b3c20c80bf037605440ab8641029a0f2c2fb87cf0a82062a0a6c151029a10641fd4151860210641e585c70c8217dc0a884cd1012083c46f430188321f1a0a8cda10a8e05443fc42cf8526038c6ab80bf0c821c2c4ec42938376297a10fc1bb1549083e204851e82730c1c0a140bf8272055c05f8a4d1e6a23b205fc13902a2022c10f820f0d8e02fc1e584d507f5083e09c86b71b4e05440ab808b09ca114c14982cf09aa355c02988c111d622346d088a3083e22d419286171c26093c291820f00fe10b43c3420f91be23ac45580870b7a0d1457d820e859f04e4149821f02ae022c2728f35082a236421588df0996134c2298da700961adc30b8e130916347c27784450e260c043d1429389a6087c6b68da702a2055c14984d51aae014c475888d0916228c39d841f048235dc46f80670aee22ac2de85fd0e7a12544684293843e134c6d3804b02a2055c045829b082a23ac446848b11b2132c46f84ef0e221c4c37a86ed0f4e0b3c455859f08d6228a10fc157039f23340ddcdb7039d04e60dd81390b4a087c09cc4d3083616ac440885f10fe1adc05b8f35101207c424680d91aae36840c3884d10ea17fc16882930272129c19587090cfe0472149c2d101b2123438887150d7219bc14986011f7206247fb8824883706ec269841b0b5213a426584eb1102217c43f886f1b4e35b419e84d51c3e014c4048371029a20742bb873b05fa21d441f808700ce16f41fa85fd05c21cf42638824837716a442f8877079602fc40e84d5037516ae50e841910a1106e20d85a9843e169620c8a4c8837220442f841b091635b46d3887f09a613bc38b87391aa620240f8814d00a6207439d857710ea20fc04385bd07ea131c17088248aef0cbc3b2446b835a18ec6b6846b07e515164c385bd12f513b62d28a6289af0c2c2a240bf817e18b40e744199e3a038a182c2350482091c4a4420f80da07341138305041d104e71c8ec10265101e3068a1c827f371c7598033027d0ece6e3826f806602820b5c4ed112205ac27688eb11be133426984070a3d05ae07184ed02d5028e02d80a2843f1ffc071416b8ffe23b2071c4ed017e07c447184ed03e2368445a826f09da07c4272816b0cb615dc1c388d9065e038c7858ecf03e20ecc26b848b0d6219a428f40e389da07c4137816b1d9e22ac071821f1181038e45f80e3114105ae27680bf03e2238c2bb826f03e213b46d084190976236445a88eb1182132c209816a883313b41378ee709ae07c446c88eb1146226426584188aef13b40f885a904dd106624586ac84df13b413786d700f6139455b426f89da1b5c27681f10a8e09bc4d6874d09ca10921b4ce1311c509be2768ecf04de07c420c88d911d622ac1b488ec84df13b476785ab06da02fc0f88da70d6e012c05b8577114e227413788ba8aef13b41b68da1017e07c427285768b5707c446645778cc60bcc3ea8e131fa9151e6d0818b1105150e178812882d7135c245816b133114d61918efc89db3b3c0e744d59aae073a195c4931299072e19581ca85ff17e417f431f863e135201dc0790075105620a804c83f307e452a44198a8601321d9c887009907c608581f0855b134c15641cf9e6a073a11bc12b107e08dc42843af85c6049a1a3c547120d0a46148881f03ce3002148cc6f0aee331213ac419025108de1a38a2a839f073c4d581cf05220ecc11b82751aa61be41d784ed018e04cc02588d306f6219429a43af8766073c11b8d530df20a4413a83af0e1e1c6213ac91702a2215211bc2910b561cfc39b81cf07661abc0838275046d1cfe39b81cf05220ecc6d0810713ee25e451e45ab818e04cc02a85aa8e6f073c39acd531499))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c07d813d03fe26d40e680eb144202ec1a082330ffe2a4c53389fd0b3a0a9207dc9b501d6288405d813d008607fc0f8822f0cba369c02580fa845f04f40ff80bb04663ad4043872d19b103ee15f841681d704f40ff80bb068208cc75a83531c521cb40338ecf136a38cc35586d30e3a23443f682c90eee27f205dc0431475007607d8eb50fd628dc07580bb066a01cc46d8433002216ec093801d05e2071474d822f0901030e3f584e10d2e030c55642f599ae177469542cf8ae23642154c4750a2a132214cc01b014d07fe02181fe84bb369c32e41ff83fe108c05141ff83fe013475a825d05320db4602429984ba09f475a89e705ae3ad4767836d1b42263c4e889cf153e0364386427d8ff638c212eceb513b107fe12e87eb0e3a3ad4250836b1b8e185c4e889e303fe279a12eceb513b9078620a80ad083106ee2818fbe837336fc31f41718d4205360a6859f096905365328a7681ef23fc47c859d125d02f62f9892c816320bc796815880d3035c06c891080bf23cc0a488248087192c02187310e82196a021c0f7029a017c02181bb0d8e000c1a787411aee36ac712803101621e0c158841f02d602f40ab822701b22af455f81711ab601a40a8852482e313a45a0414d83761b1c0018d57009a010c3a080f702a2185c05e80d916a503de197813701ee05946bd40f7808606ec363800300be1d0432580b102a2185c0b8878681631d040dd815880ff02d40ac405f865e04dc6d081bb0e8205646bd8017008606ec3638003065e387c1f980b10209010e3a0826b0e8206ec0ac874100be355c0ab874103761b1c00180431aee017c6ab807f017e107c6d58041010600c43a1808702d60534034866d037a061c1fa82e103c206e203fc0431aee0cbc3b3405f808635dc6d580411af6005c0dd832f1ede017c37081d100fd017e3a0842b065e35dc7b78dab010e02fc258805f09aa132c16783fd17a1010e0dd86c700060d3c19780f704ba3ebc2608dab1af6005c39d804306360a641af425d81ee0aa20ddc64b0e820646056865a82e31d0432d8087017e02b435b84e71ada369c21580ab03760bf47b48d5707b63ecc01a861717e21e8c61c8d051a2e323466b827d0b0a31d2058cdab02ca0cbc70480350c4a0d3c3a082f50cfa085c2c781910b86061c813407f869e01fc7d7814306e635ea03fc34f065e13043468d7a80bf018c0458051069e017c26e86c700060cbc0b88f9f098210ac18083ff03a201fc12e80b107e50ffe04380bf17a10c065ff830107fe0ab22a3c0870c51150620f851f85ae0332284c96d1cd913be40389330bae177c69f44eb8c760cdc776858b1fa502fe05f8fe888bb02fc22e44e9817e3eda056c0bf0159013605f804c832302fc0c84027817e009a0cac0bf0329139605f86c889b302fc53944d7817e27a226ac0bf10f1134e05f8a8a899b02fc53444cb817e21a2263c0bf144512a605f892a894f02fc4844495817e24fa246c0bf1329122e05f89fe88d702fc506441f817e239a20dc0bf11c9106605f8830882b02fc4e34409817e26ea1fdc0bf136d0f2e05f89c4868b02fc4af4325817e260218fc0bf12e10c0605f8a7c859f02fc43842b9817e2752156c0bf14e10a4e05f8a0684d702fc5464237933a031c2508769024908be2c08d9882e705cc7fa8339045d05ce077805908a201040b9873b0b2905ce25d8059046e03bc09084511fea065c1a8826b0dc21c840b9426b817e013412980bf009a055470c425390be052c40e42519af6197211bc3390bf6197405f83390bf6016437d86ef02b108be0e88f651b0108ae2708e291ae20a3210fc22f0456216a107c3071d0907fe306899281c7000c3638a3701c6287a0f8cf27136907ae00186c701cb031c7be899d093a219434a8c67024a04cc02980e483770dc400884d7026d04f605f8a6082433cd407040e98ac2041a070c0030d8e036c6ab84291e81036e05f87a902b102d605f80e8800735ac79a80e1000602d406d890b03e2053c06d884c81c3036c0708003027a07c4090865d03d607fc0dd412181b6038400187ad024107c606d89f883d7057c4258845109220a44218781047e35847b9413d81b60384001851113f204860dd884c81b73cd400180e101b6190432e81ff027a07ac090860d03e2244a0ffc0b50f2107c651883430a2e36dc4d1413d83d6101c090c0e108a607ac30b80db0c8219742508f630d8a34f206dc0db08a607ac30b80e100060b2c6a9865d027a28cc3068cf30242251a09ec14f1101036e0f580e110be354c06d8a1b123e0ae41278733027907ae00180e106a21c746a980c7094235444ce865d061613ec25e844b1c7e14ec3028d971fb103860708068837b02fc54741b9817e260a070cf3501c1062e05f894082af02fc4e440e1819a038400185f902ae02fc320866501d221e405a88170686145c6ab883082af02fc320866501d221e4434859b10e210ac1fe8d2c81c302fc00181570f3a0384547415b84d60c7a001cf3502b61e5c001818b0372000c6b581bb829e242a0dccd6b13f1062e6b580031099056e0018da100d1055e05f80cd02b60562034c0bf141d000e001879700d103b637e814301c70c1c7b74069817e01a44f540bd817e28ba034c069017a056411883570c82197c5ca40bd9e6a0332034c0691aa627ba034c15700d2) (q (ReplayFast.packedGroup 6 0x1a9c14788de83bf01346ab88a31b56016c40480f7009635ec05b82391b4622d415a81878b3a23aa07bc04d1aae36ac02d832f1af623ac46f88091182228c07b88ed0cda22ac2fd889903be034445a40f791820d2c47588df1b56013402d88090816355c451832f0cb23eac0c3865506c222d45598b60817b03dc05e447590fe0a5e2778933052e24cc2e985d919a511b60fb85b288d705943b04461848611821e5c0a3081a0be41e5446390ea16f441f4461848e08b44eb412982521d8402640af815e02cc1a7c125069d117e59e811917b911761eb83bb008e0282089cbdd02262d42215c5710145106e1e580a288330d1c06b872e881f0b942bf427584ea029a0d3c1a70145101e20780a288032f2c08a8b4882771d2c09d838487ff15fc09543fd80461d4c1e78dd087e73294657839d19890fa680680a287130e2405142d58bfe21da161c14502861b6c0b28862841b083416c82d5058622da106c20d19150f2e5cd89fb172d01e603c80a2878f3ad41b5c07b04d504ae09580a284fb158405141ed8316052420f413d88c612b42304107808e1ed2075c59d03d902ee24c80a386d6028c083813d04fa07ac433815511a1028e52e80a300061b9c08340a394ba234408380bb0086219c51d80eb014502ee083815501750dae51d8043020d0d3e339804c85830b044f842898512325c64a8c9307362882166c2cd1081038676780e083af21f41c24185865a0614737852d03ad0c9e5c9809d17a90c660aa841e8623385402641bd85b606f217acd6d0c910a0e271807705050b6e056815884db03647804263808e397a0eccb730f1a2c4a0ebce4f0b5d05363018310807700ec31c89ac81d303f4709407985b6098c1368bbc807701e41858d5100f20e1c27a831903b2075c21183bb099210bc447814d09ee3ad40268103007615fc18c80e90ce500ee03c838709ea0c640ec81d708460eec264842f029a3ad4081888f007626b2167cbf105ea17442e78cbe80f326b41a68079042e36841978ea91aa23ca215ccdc31b890a6e15c8bea84a30f8c49e41f98a0e40ca0a6c36b069a0d3c80b82510c0e3c7475484bb03f20ac414d814d0bf205c46f3875b0cde0b3c317414d853612ec0fc834f065e35644878f1d06d60d3480b85b5139a26240a6880a85370d3c1a68ea905620a6c78e804d06d6405c1288607112a29dc54883270bf2133c323875b0cde18c4243849309f2137c543436b9ab20d341a79017142a3564509834d069e405c12886071e3a0a6c75484bb03f216d40af804d05620a8c4b0857313360f1c11d875b189619bc0898632869f02b43d24323869e1232128c323015a09440de432386d60b842bf834d05c635646d589ad1e3a1ca46bd8aaf002e3ca41918639043600dc27b84f51b2a3d641c28560852f332c2e78ccc84a30e1c3208251052e2abc05243c7940a3c544cd429786d60f1c211838700263ae427a84f706ba3ad43208dab04a2013c04f829703b20eec264842f111e03a671780e8878f0e1c320865a86470dac1718d591e5201e4191436b86a23aa21a7c46b0b3a284a19ac335069e254c4ba434f8b3a166c4a7433594ee25442d0898486470d441e34303811607aa180c54d1cc90bf659f810d16a90ae65f982ad8b9a2fda152cbbd173204545a3425f89360e5412f8ee8849f093c22f41ed868207340f687ec845f02fc043822e84db098c1d18bd884c70b6c1d683a1177d032606489ee81cf039c525420d85ae1f4a0d7c1af18bd07ce15d8e37115d07c654d8ce2825704ac3e5871b152d078e268897c835f04645958b39035e2ca209dc53b0cad04ae3e58baf07362efa073c54f13b1028e04580270256106c02684230ffe028c073888a825704ac09d86e7092904ee095835709421b9c6a98a171d9e36844ce8937128635bc49688fd1426012c1fb820c8257022c0138d5301cf2a4409584db068604ec0a88a130596039c11b8a3101ba1834362850a81cf054450985f91d9e114c1ab804d113e108c02d89f51ade033c222844307d2233c46e8591037622241c480e70b8105466b58a93009904ae20d8d6b015a0d5c3328a13015a134c19183430256285c76780c7133a0ab426c85b5079630f40258f1508021d74181826303e5009e013814b1289039e1c88c6d03c63032013c87f01ce0544013835306f1009e43f80e702a228c406c82bd0216124c306833d10fe35b4229861706ae368470f8a1305e61c0c7808ceb18a630ac35c8a6b09ee3ecc3a28ce519c6009c319415186ae197416b810b06ae05441b68a310c1a33cc6d082f282a3114c1b6861681cf042c2298357015a147c3328da106da134c5098a3105e617e43068cf30bda33c203dc1f1069e0544236813f00f602b400e80eb014a028421283db0cb6039a0a8c0ad0cb605420f8c0ad0cc20544056866100f602b40758ecf03e2016c050422f99b2055c114823f0571039e2519020803b007405680e704da152c330815188ba021c5fb40e7803a039c056865b1a823b141b38799032a0542073c0eb003a02b43308ecf01ce07c626c85b5084a34a4201840f099905460a8857f1a8d007625080eb008607c40ff82330e3a3ad400e8617054a1cbc117848f1fb90a9675a87b0845f16f451441f18086007438e804303fe3ad42a780870c2e2fd407dc4071489007624f801c81d7) (ReplayFast.packedGroup 6 0x2e0c5ae8ba903ca26f41f581b91765135629685310a0613a20a9c4d502a513a61fb84e391720af226ec1b51ab5054e201815289ab0fdc298852d0a06365445c82c9857a17742e78b8e857b2f041cd8bb082a33b3c4e1806f150e010c0758a6f14f624f4237803b13cd01be522806f01d7108c19d406f950e3b3c0378151009a00743b189c31416145c6a98a8880df052c7678a87138624f403d83c7003a05140758a0b0eee2a4c33c8a2d14de012c15e806e81d72a1c76789c3047e0b243f680eb0d9e2a2434e8da70ffe012c26a44db8296051226ac9e70f5629ba1d4cb9b172e0ea45cf44b59b4e16d2244c14b1261116e6a28d4b03f2366222bc27d0e960aca213cbc907362ee21c1c57f04f90da61d48bce8687193476442b397ca2f041d28bda82bf0d0c159815e868728c44618a250b3a267a1a0cbdb1762028c5f2433797822f6c1ce8bb0864308c4681430596c200545d542ff860a2ed2174c4b5150d0afe28283830775073e52681cf057e26a2165cb3b021a2d3a15fc59d091229da12bc40b045618d211ec42b081618ca118c0a3073a34420f6c0db1e6a07b40ac42259e3a01643db41cd881610ac661418785d202920c0c7250dbe2a720b4c0430205053e1e78e2e828b0fcc4518181084e23340b488ed029e22340a28353083e138402681431f3e03cc3bb8371116a04cc05b818705fd060601f8809084e233412488ea82d3053c446814506a60de420f414591d6053c446814502d20d5421388cd11820cfc20f84e1009a050c2738d571b4223b422d88a282d300fc40488eb084e2334455823110361ec20a2c04d028a355c4514145884e233401f8809047a053c446841f11d6237c4b588ab1036151a01fc34111d6053c44683c711560d0c45181cd084e23341128321083e01343c284230562051401f86a90d561a74369865d0f2a0b2c31d88c1116a13ac19b8257030205a47764145883e053c44684e1084e23340a28353057e23021a0c8eb08560da201fc8eb0686228c21388cd029e22341e388ab068200fa1b4c427029e223420f804d119a0d0c4518321078e22ac1128def0d9a1a9c22b86d10cde108c60184870c6638c41b4445791d60d0c4518427119a053c44683c711560d0420f84e106a6051401fc03f11bd0d0e20f89150099053e0a783f31145053e22b88ed084e23341a188eb029e20240a8845b8a2e22d222bc427119a115c0a7880888af1ffc026442780d6107a1d5c39d17050ade1d58235846a0e7c0518caa82df08ec0b78b5882eb05d415b845908b630ba15bcc17182905d66188c3508ae3062031c2b700c60b0418182f680c7109c1818063009a052415082390a2205d2213c0630116109a160c09d1735018e18182f70542018c15b809716010ade181820c848707cc1218963056e2572121ce37058105d60ba8249048623c2269c091013a2c6a268c20f1b3513365f580a31771132e5818b05073a2c220bac1751239000e00186c689832edc1cd8bc681bf011406f4305978a0e6c5e94107885e3ba408384c88473022c3f2821e844f0c14113898d04722562113c227045a254225ac60d14610a861508243048e08e44d442a185420904124894a854316dc4b341939816303c1ce8c1282eb091c47740df87a20eea069cb5901a615fc0d581bf096a12b45b68b8517260e343108b83172a2e442988ea11bca1b5457f8b8f0a1a05d45c683d901bd05d62a9802d02ba149c0ba85830d0a17241508609032512d62568b5902ba155c7cb8b6d170a2e340168553073a149c5c18ea11bca2bfc5c781750b061a142e482a1032617a41438614895b2e1c1d08b8481a715fc2ac8b59035606fc5b68e3b170600542958e9b162a15e4282852d0a5e2e345c880d31c0a2e3a069c15d0a9a07fc2c186910d32034c740449f89be374224cc19108590f963c680a4840b15b4305863283e308140f88ce108b633aa0f8c45703e105a60b48e7307c912560018ee10d8d1246203842b0bcd123e773865c890319644424463899e14d2230c22b085623c21d5cca3195a0e74661423599420e9464f421f875608d4411821f107108d6230823512ad0eae4b3846110fd028e1d580a28823104405144038806028a1fcc3f90145107620e80a287530ea4051437d86fa028a206c4910145102e24780a2874b0e9405143a38746028a1d0c3a101450e7e1cf80a2873b0e74051439b8736028a1d6c3ad014508ae2ba80a28163164405840cf819e08aa202c1d11219097e26f825e8603133c2b342d382161032061c0b90185087e116821e83ff0094180407b83fe01ea15dc2d305920af44ad41f3857607cc4494401990e069a1d3c3a701450fce6ab804c87df10045cd417b942605ec4d443dd9bfe2f3215ac3ef08ae1154626428f98860fbc22c8cb083bf039c0aa80f788c621fa06ec4df09f501ae6d5804d00b6202403588df080a028a035c0f7050e010c446804d1aae228c6d5805b101201ac32c86551e2223ac363810304820374622406b809a355c4518dab00b62024021888d11da23ac120859d03be0f741ed80a311be01ac14788ab010a021c3df8c36851f010c1978dab1dba13dc6118e5d07e5077e0268d57114623b40ef889911d616746d5805b101209041948043051e3e4465c88b50bf236cc65e428f809a016c4048241111a012c45587790d36))) (q (ReplayFast.packedGroup 6 0x5429985310a5a14bc2818285031e06e401284f7011a2e740648b631712099c0f28178804b00a45bf808b085a14b4298842901a6140c2828031004a020c27081a9032e004c5ca830309f617bc04b8b0f01be119c36d41b98a622ee40c7808b085a14c427b8bac831f14bc29884870a060a140dc8015031e02320dcc503050a022c21483bd002a14cc298852f0a3a06ac0c4c487031202320c7c62b172d06261ce8b5f02ee2e62046c08d17bd034e023804107cd02765e4839d177102365da839d178900a600a85330312070a013c01509d100967068dc907cd00560d5852d0a6606fc0698027004a09c40468dcb0372141c28e8b6716f62d3c00a83810db217240ff818f00522fb41438d9317e10236046809d004d05762248c86811b057424c808c82bb009404680d30a6614740d58b6b002a17c434586dd02ba0e02138c025004e3a6c06985330a5a14740d58b1104e22c82012c0271d36034c0df85330a6214b428281ab16ba2dc45d88b1703ca00940488f191c0a2eca013c52f0a620bac04682ed09ee11240138bad176a141c28186210c262eda176c0d30a5a14c40138bb104d617443938bb285d7009c2988bb8804f034c299852d0a3a06ac0138b5f178209c600a8270804f023406981bf0a6614b428e81ab073a0bb41758b7716ae2dec00a85f10d161b7401381bf011a13dc5bf4027885a009c1c042ed8db2023406985330a5a14740dc82ed002a0e02176cb6716c60bb43938b6885db174413584f716d50bae0d5853301a600b42e48eaf0906080c7138b69002a034c296851d0356389c5f682718be21a2c36e8381037302340aec3bd004e10a2046c15d0a66024c298830516c2034c296851d035609045d58bcf0c1e1a2c36e8381004e023413581590ba22f4475581b884832eac5dd839d179505760df815d0a5a14c42998093060a2d8406981ab179e09c45dd8b7502463abc0c8c2031c4d05763718533012614c41828b6101a606ac0ae83bd190e38f423f85030a3a09ac0c88241117205620c8cde90d161b741c08baa82bb004c282850302b9034e0498b87032214cc06940bf817e336216ec4f70931064616e842d03222e52069c0d317110b7627b8b94859f11dc77141b989a62e1a046c027077a06fc04985330a5a06ac2148b61011a07743c98f4f0d0a17245c381b90e4e048a0dcc5050a06321c6e284df00160eec23284f882bb321c6e2902d08c9048e5dd8b751d122f42046c533077a10a45b085310a5a14bc2818bcf06de0ef4214882f011a048c0f28b8682470ef421489bf08921b1c1c48bba811b0a146e28fd7011904362968bf2804f14b4049810d004e02b41de8bcf0782136402c8b06804f0b74013410d877a009c298852f0892109201dc0ad09ee1942013c027037e024c296852f0a0606ac01d80ad0ca204345e784f707220322086c5030a0e184c2cf8593021a2f54297852d015a1944299850309ee0e446ca81230ba2034c66441239a760e7468b410d8a5e14b405686510a6614c4281810d0ba2048c0ae8b6109ee0e446ca8c71073a31aa0aec551015a140c28e815d1e9e1a142e480290cce17ac0dc84f70722365469c838d1a2906e662d839905fd048e6ca8b7c821b2d640ae8f4f0d0a2db428e85510cce17ac5c8403b804e06fc299852d0a5e140c283851d035600ec32e861317e6167c2c9810d16b2336c66e8c8302ba3d3c2f585510cd504362cd8a4d0cba174411989ef021a2a242cf859b077a18344e68173146504362b5872708b503265e0839d17b500ee1de809300860bb4170804d020600ec2518a5b09ca109462c403b85da009c02182e102060ef402681bf012614cc298852d0a5e06ac643803b0a0e140c30c85050a3a1714064810d05fd03260648b4f08322fb2064c59b0192044c27b8bf6821b2d84167815d0bd62f3c2cf85931e9e1a1433385510a923222013c0930a6214bc13580270892048a013c0270219064e05d81538bf21bca013c2e5028a0bac525808b004e2a1a086c10d04d6022c1be81bf012614cc298852d0ad6140c28381ab03720bac30c82e917aa2fc41e08d950436054c04f84f703250bae13582dd8a6214bc22441b986fa06e41b7865c837309ac713808b037e14cc298852d0a5e15ac0d58bf30b0211240a9c2e908b6337463b8c91040e0932091c26b112a0b8430b82e917a90436135809d8a6214bc28184490721024e298852d0a060fdc0a9809314ee104443f809d077e138a04ec1530a6614c4296852f013a06e40868145057a13541758a1316ba2ea413483a11662048c5d6410d8a5e14b42988153012629dc208887f013a06e400983f70a6613ac0df82bd084e02940858a77082209ac0d58b5d17522e0c5b881e5074200b43478bad176613cc2c684c9089210c472f8b31021a09a45a28a13005e0b7408244eb8a5e14b42988153013a06e429982bd09ab2d745c184d5172d13a629981c282f707940bd44d586b20794133817b09ba284a0dcc3f705fd02762818153012629dc208887f07ee22e2049c53101262e0c0a981b9013a21fa049c153037221fc04e839b02a606e443f8503170a0a140498b148373054c1fb83bd0a66140c0d5808b09aa22e40dc839b0a3a2e145af81e5002a17c4126868904061bfc713853d178506e6298853302a614b41fb901909aa140c45c83f70a06) (q (ReplayFast.packedGroup 6 0xc941a2850f1d7902ae135806d05b6078411484d680b303d413580ab045e03b4086852d00da056419c8059020a03c2086c06d02b20ce402c81fd020b3a7c09840f581da03d42bf81c1020a298c1968074820b03b42bf81c101ea09ac036815905b604340f08105149a08fc5ac80ab19aa13640f4805b180d04160828386821b055c07a826b0b3a2fcc082c06d05b6196a07ac52d00da0b6c07a8d9f0b62162c79e807481eb01b416d8ff100e903c603682db02b21c8c0ea816681db01d403682db1e65038e5c483ab1709033603682db0a1102fe0ae85f901c502e62568b8880eb033403682db04d6198405f806d05b6198407680f101ea01b40ac826b05b6082c0ab859d19aa16d40dd8c67104227d46df8307061602e403a821c81eb09ac06680f100da056411f820b02ad02fe05f823302d503c60ae80cd0316052c20f40ed80da06f2070c39b168d01b6070806c81c7368425340b580d6013c04585f7081a35ec021857f08c22f645f584f708860f743c6812a8123355c0b940858ae6054a03fc2a30729013e071808b00fe038c19786530d6e1114071808b092a010c1978365069a02141a580911b4e1e2427f84df0caa1b1c0818fd70c2e371c027409181c63c5c1978653011602d42d68d7b088a1202027c04f012205d2075c149068d038e32c80e18116010c0f640bf810e02fa06dc407004e21fa069c3ad170d033e15088370ce221fa04ec09d1ef9030e2668be2815b0e841d38ba88157197c05680da802b15fc00a8d98813b07ac11b809d015602b4078849d075e197a04ec6fb013a0b8c06d809d05ca0b7c37d80ad0a1e06545f540ab8606056204ec0f1093a049a03ec2d1032501de43f840310e901ce659839f1951018e5a581111739018604e8be280a7052c42f4047808e0572027c2b5051d011e02780eb03d6013c0758d570086011c6c281370cea04d402987d705ee088c0864047809e03ac270830706160c347158f9f0286011c1b88061096203d433b83d5029a0ffa023c4e1060e0cf4715830d009e03ac6ab80430266033c031800700fa011c0698189044637440dd8e6d027d018e27083071f3e1c12027c04300c6057407084e101c6030c099813500aa013c100813880c7368403140658576090a031c15d09c2019403181330f7a01dc039852280c705740328055009e03b402185e505de057c1e380630826138402680ab010e0b4c09784e7034204141fa83ed0ba2261a097c043009a0574169806505de057c1e3806308261bf417a869f0c2e0fb40f18ba4820b0154082870281570574032805500861794177804d05a602aa082c67707ae2e82076c313061a0a3409a40ab8cba2e9a032c06302ba013402180650542088c4b587c906aa101403e82b9015603b408286c7081a1c1471182f9079613dc5ce411b857a2f3a082c04300ca018c0ae816d044503b6021806300ca013415080ab05f22e9a055c359059a208a032c06300ca05ec7b7812f009a010c17c817680cb018c0ae80ab09c201340218e2b0f7a19d47eb806505de041424d811a81571384076406189c201841b883d10bca02ac07a855d058505ee0bd8b94831304dc186830709c21ef40998263051905ee6d380430cb904fe09f82b6819f10fc067411b9702046c5c4415f82ba057c021867505de04320bcc07b130d057e0ae806300860db4177815f04862e020afc33d05de03ac5c085b502be2e320bbcb81022e2cb20aec36b02ee0564181831880c7010c6ab806306d605640ae831082ef010c066415d86d60482031c0630672010c070867505ee04361068b8080c70ce402186751d9e018c41283390cea010c03185111d9e1fa442f40cb843e091443f40c98a7211b2049c57f002a15e2046c08d04620c841d28cf8811b33fc697839f1a15009e20e841114ed00962e88b86802b005404985330a6214b4297802516c202340138dbd170e0bfc5e78b9b04ce1c9c5e885d1142640240da8d5b0cb902360498bd7004b005429985310a5a14740d5808d084a0ef4012815d17422d9c0bb8bb0804b009404681590a5a14cc2129019002a14c429780c9172e2ed405680150a6614c429780cb082a043413381e506462e5426e8664821b196c63440cb84d60054299852f0b3a17e424680cb0a82196c1b140c9811a14cc21283bd004e36f400a85310a5e14740d58189021a2e240648b62821b06ac2998015011a009413582dd02f103266d485f0811b009400a85330a6206ac04684f7019204345dc8179972a17445d38b6b17ee0d640f285f11c4e3d0c344410d89ee04320aec52d0a5e2fba064c08d09ee14b45f9808d09ee00541b3852f0a5a14cc5ca8bf9174e2dac1ac826702f502360138dbd004a005429985310a5a14bc28e81ab0192023443f8429077a034c2d1808303122ecc5c185d11761023629885330a5a108c04f8991011a0a445d68bdb1e1a132a064c531004e36f401280150a6614b40d580c9011b0054298808d172e0e745cc408d8a5e14c4315808c819336f45ce8b89177a2c745d68b6317b60d640f285f10d0a1a2439586b3052a092c0c88bdc81072e245ed85d117b900a605d857a804b00940148b9501222c92014c0250052022c21483bd085a005429985310a5e147427b81ab01062ddc0ae818916e1020e27b81ab1b7a0dfc0c481ee804b022c2168429077a) (ReplayFast.packedGroup 6 0x2845288dbd0b6a071435b827704e5043e3a98ec70e9614dc36581d5069e002400281d70262064403f81bd00d607146e2829f021e00d47dd41d781da0d7447d85b4832310a4098c13103220d0a0eacec7025107460de8428821f0b740598343021d05e61428dbd12ca028203fc2dd016615fc03f842900d600d403481d081f310bc374406d80da2e2a03fc2dd00fe03e403f804d0afe0b747a68ec702520d3c214806b078e3a340d78e2d02f2151422f40f98afe09f4214806b050a0e446e280f902410746374842f072101fe214804d0afe0b74059859100d601a403f86e9072211c43f38dc4838f3b3c25a41b9837201e20e1c2990e9506f60358092815b09040568241175a0e6c5de41b9822a1a8c20040bd817a052c0e7415d82b20d4c0ae865c8313045409b842f08520f3c0c441b5956221fa0d6cbfd0ba6173c69741a9820a024c00a847a831f10bc225411f93621322084c109018f031c0924109806a294408f8dbd1d6607142398753089500d6063827d0ea6063c0e482e5024a1b9c13e8753038a00d40d480af878604240578280835309f40cb801b0265068615985db0ba22f9a0cfc1051bb1063e6b580c71e6a063c2a140b586b224946044059816a0162037c06f00b105460a880588337127c02c41998efa016206ec0dd00b1065e0eb8058832b276c02c41939b4a01620c8ce8b00b1063e11b805883171eb402c41898f1601620bdc67500b105de27e805882eb1e2402c416d88fe01620b5cded00b1059e788805882bf0e5402c415d86f201620acc61f00b1055e224805882a7359402c414da04601620a1ceff00b104fe80b805882771d5c02c41399c52016209bc6fb00b104c66b78058825f225402c41218dfa016208ace3100b104367158058820f300c02c410589be016207fc4f300b103d6278805881e3128402c40ef89c20162076c65900b103ae211805881b713fc02c40cd89f60162060c4f900b102ce27a805880ff0164211827d08ae3b1c36580090ce604a4050837700fe03fa036cb8901462e0a035c3e11dce25b2034c58908b901961d18bd480a303ac07b40398072012619c8645026d00e66ab80591d9e04843ed806b009201440cf806505de00d401c80690f5e144402680f1088603b41e54069867204d402c805100d200e401a842f09361b92034c0c10f99012602c8051033606640cb80ef00d63b3c090833903a214443ea82f300da033406d84c3098a0c6c1098049086602cc21a861d00d1036e02c851100d6033402881970332036c30b849b00b2014419c81970a2201ac0cc80cd01b6185c26f8ecf024203d47e7847c81eb01440cb861700d60334767812105e61f5423c901c81b73b3c09082f30faa0ce47e7805900d2137c0e3848480db01440cc80ef06720744187831715421f6a034c0690f5d0146767812107e60164767812100a201ac17980db0a2201b407a86fb020501b6035806d0cb903d65f18ba7022a2d5206dc05901b63b3c0908d57009a014403585110faa0bcc07487af020603b60768b4302aa0ec2076c05902061ebc17987d509ee0dd462a40e98936016206dc339026a0164767812100a201ac17987d5067207442888d57009a277c1d4872704361f7424d87af106a185c06d82c105110336767812107e5019603281f280d3036c30b8103019a314c64e83b1049201a2066c10301f60ba40748249188101b602c8ecf0242014403582f30faa0f1402683390a22033407680f50f5e040c30b806d038604dc0fb8f1709ee036c30b804d064e055407d406d80b23b3c090804d00da0f2c27b8a6a81eb016424d80ed80b20334767812100a201ac17987d5078a144407680f18f5e040c30b81f081db016426f863b1d9e04841ca901b0552002c6e040db8bfe0dd462940cd9d9e0484028806b05e61f541e2806d01b626cc06640db80da3b3c09082f30faa1564066c429075101b619c826102750146036805108a2139c0d680ef08a23fd41e283390c7607441a8863d017e053439082ab01b60ce476784290199036e0e0855509d9033609d812a80a301b46b68ecf0242014435b806d867201b409a4091804e036c437406d8122098403640bf80b2137c24d810680db3b3c090805180d60be402c8339026e01440e883510c7a086410b837305560a9c12d88e10066097c733406b80b20ce40e88d7b069a0e5c6ab901700d612ec0368ff31b2a393474e81fa80db01ac6d580511af6067c291406b80b214446ab8d7b016e0d3480b8397056201ac4a3890b12620b1c489406b80b201b47678121029201aa036c059069a405c76788811d9e21347678d5710de133c6bd80b7072e0ac443f8dab00963fbc3ae86f106023bcc427405980b201b476781588157157c03ac26f1b89016603682db00ea1e940b5826b02ae08a4135805900da0b6c215865b19a1016602c855b01250166036815905b63a6407680f500b205ac78e832f019a070411284d90b6a02fc0558b8c817f01b40ac8f1d05b6136417382e104d6057431b80bf0956133c6d583fb0952122c263804b06520d2412740bf80da056478e82db09b20b9c13580bf07f6122c24b8daa817f0b9c05f806d02b23c7416d84d90c861d74378826b1b56012c4d08301081102fe13585f9017e12342378292819b01b40ac8f1d04d60b6c192831f019a166c6d0806d05b6)))) (q (q (ReplayFast.packedGroup 6 0x1bc01ac00b006a0b740418727026902ae393800a806b002c05580b5078e1c9c01a40b5810e002a055c0830015027e00580eb00d636fa041c03f015501be6ca801e80772e141d28b8a801703ac041875300de00ec03a800b013e0f1c04c8046813f00ec037807501b60514075812f007e04cc0e38da7088604c4159409981de07140e4886d1b75002e01f800b087e04ca005c09901d600140058385057e14ec3a580db028a1ba405981671a86344c1d28d36813303ac002800b070a0afc04c408380de00ec03a8045007609f201ac0eb007e071c01a4075807e01d2037c0eb010603d4037803b0119026607a803f0dd210ec099408d807e03a41d9804585ba04d201ac0eb006a0514097803f008a0232041c083007615942818dbd01d600d40af827d003e0e141a790450251020e075850d007e02843ec803b0106140c04c856904fa007c1c280f9069e04a4151877e813303ac286803f01421f6407c83b2810703ac01f803501ca0eca022cda7026100ee07580930a1a00fc05087d9025e011407a806f05ba01ac2ad8a770dd200ec5fb8b9517e6020c05a8f4703fa05c2041c03f01d6039c26881ce807703ac0358439007501be2868503070a10dc00380131da5011604980eb0ab2140c02280dd00c2007c1c2834f0252001406680ef015e103c1bb4045825e097401fc03f01ea04640828045190e02cc0304045807e02cc07a804480d3156404940458232030a01fc03f01be14340228069072638f40b6839080d300fc02282dd01be143408c80930269011606f850d02320114049827c808b037c286850501d611a403480450232027c1108dbd072200dc10d81f5050636641a0806d00de031c026403f807e048c374809f012615542ad821b0106051404c82dd17e62e541458bf70ba227b204cc09f0126156c2aa857f0356156408c80e3066e02742c185d1018a02f405d8bbc81071ba404f803f0126156c2aa857f035615642b58123023205ac16e8099010602742c180c9018b0274071821b018a2c5c5b883f10a41031667b80c51859032608c809d01c6027c10d80bd177a2c64062c40b041210bc4f240bd84360e7412c8b1d07e2278204ecbc317660e745ee40838232038c0648bc317660e74041403f818a0b7404e814502461ba4262803f08ca119c05e8bf2807f031416e809d028a048c3748109087219440938121026210ec01f413181d604c2093c36702d20a743944121818a0b740918bf28213042406282dd013a051409186e9017a10ec16540bd82320fa404f812101d6044c0978ecf1e2e02f2089c5db17d5042606282dd013a051437484c50726397c17e40c5813a051409186e90232027c1a0806d04fa10bc7598e43111e0484037c1130ba204bc037409d8dd20464078827d1e6a027475980c6813b046413e80eb08e602740938109018a0bc209acbc917d60e7c5dc41239d9e03ac00780cd14d616d208cc67b0a0a037c08c811f81ea10dc37441198cf614ec36580eb1d42048c06d81450036115c09a85030a0a037c08f85db02ce1d4c08c8bdf154e2d8c7178b3704d236845094167825e03ac07780b30ca204c676780bc82330e942068119154604c4599413581d63a84091867b0a0a037c06d814517b22aa42068119167204c6717810502a1048e33d850501be1a8c07cc10501f1047e5c58a9d17120e945c28dc50d4600dc08284771c8904362dc81a10b9a2e2a06dc0eb01e200d2064c0eb0ba2175404c8ea1003603c422b409981d6026416e800f066d02660758bf300d6376c5f5406f81ce052c1a3403f82ee04cc09a809f021900c60b3815102ee01bc49c816701b603c401f814501ae01bc0bb8099070e0d9c064834b05c20d94184897b045631743ac82af034a00c405240c982ce185c2f1816701b603c40bb803f01322d4a037c38902ce0f945e4403f82ce036c01f80f102ee0f94091804d019201bc1fc811e82470ef40b3803f023f036c0c9879b147d00fe06d80f1007e052c06d817703261e6c244893906ae0f941fc806e8193290c0a5893880df34241c4806e81330e1c0c3407f814e029402086b7088610ec222812b0066113a012c2c917a2046c1648024801f01fc16e800f023e1d2c04c806b037a076c0954099801e01fc1c9811f00fe02443a582dd02561c9c76f80930afe156c5e881dd0a1a25b40d58b750c9a0bfc5c3820702461a4434986870d66064406481c101322e6c1ac824a823f003c03f82dd023e3b1c00b83930256355476f411f8d6e1f6c2da410f8266098c382400f801e01fc07f82dd0026043c0488131023e14b46cc87271dbe024c2bf855b03ba25b40d5802b0c9a193c0bc8bd517a22dd417f8623173607045c38f4503230c142948b6082f31d4c3a586cb1b9e161a098c07f026203c40264131821e024403f82dd02621c9c049857f1f8625b407681df17a104c603f80ff001e0b74009811f82561d2c21b8007023d043e007807f05ba070c0de812a801f01fc07f8013001e0e446e3850d12da002c1dd864f1cbe04d2007c01300fe003c00589b108c9003e03f80ff0026371428683e1001e1f3203fc10f026203b44b68093034e10a40c8813101da25b404985b5117205e403f4191826203b44b68093021e09f2098c10f0262024c0e88559015904c608781a7085206f4035810f04fa06e4142807f091e) (q (ReplayFast.packedGroup 6 0x36f40d8801f0042008c034800d006a00640158005006e00147358dc71b7a02042c3814d0b5e0e4c003806c806f36f409d80d503a62c7a01acd57035600840bf82771af6007a014c0450001007e0d58069001a00a4022888f003d00a6034800d00b900860348dbd10c1001e00081a7020a36f40a6813b032a11cc14281bb0992001c1e8806f0365007e000809900d900360d58e4b001a025c000400d835636f40c0800d07b20f4c3658537005200847f281830eea169c022819b0ac6022c75985f7003e2062014cdbd1f4a172c04781b3013621fa006cdbd001a00a440c88611b7a06ac0d8802104f2280c022815301163b8c759801f0d8d00a601481ab1b7a06c433d80350042060c13c8a030a320114107844d02a612f43c68eb30d8e2c7c0a381b5062a1034092857a806b00a433d83cf06f600ec6de81811f4a07f40d981e7006a066c44740359f4a06ac113887f12d2209a014cdbd0a0614fc6e282851f4a20cc01b821b00b200d404c8a351e6a053401440599f4a172c04a8474801b00342828e04801b39ac002800d1c8604146de818100b2374204cc1ab0472032a04bc1ab0089022e807808b1985023e2e58fa5152a177c5b2408d811a05240218930811b091c0d5865d0afe3e9a045c0d31711022607880008107141c50c407b8cba033203ac1510d8d01ce16a8149122501c609a801517f501be0f38097106d019e21781a900b900c60048030803f007c1d68459169901961c4887480c706dc5c3406187362cc202fc0ef0d05011e0238b4880bb03a40d3827d02ae10bc08286e9076e0ee41e8805d071e146c6d5865d026d01760748523031d01661db83b908420e3c008404781c22d12022c0f1008a03a4243805910ee20940a280471b42207442682d90296035c42f8d7b016e111408e81430cfe22043a785f904ad016607480f1028a05540a4804700b2248202bc145008e017a022c0450012004c01f857f014e006c00488730255011600480e907ca00241ff8009053200ac009801b086e0e14282877b099100fe00480e907c900ae00480a6803700240154007807e011408d8bc1179e0e845ed84431556001c5f980ff10e604ca003c03f008a046c02b8de300360014003870480af011401f8bc1179e0e8c5f24045807e015c1598bdb1782002400a8bf102be1154363403f80760dec034834100ae01a401d836917c900f60048428807700ec5d88be50a62156401e8751070900f62ac8aab190e36f41428b7b1642066c1e783d5179e2c340478de51c9600f45f681ab00e100ee2b58bb1155600ec0008bdb075a2f3c01f8bef088e2cec03083cf00ba36f45f88b7b008a114c08283fd09922a6423980a9169d018629d8385000e00143518221033d01761e782ce808b1b1c7598459169d00fe01d862717b500ee2208bef1c7a411a01ac3cf023d00b65f480bb17c200b40328bc6805b0b745fd402b81fe00c200fc3ad17d100762608bd4800300240528009003a029c0608105003e01e408386cb0082019c0458727012615fc2ad81ab006a0704015808904060114256803b000200b41d08bc316be2f042eb824c805b002401f802d16e90116004801f00f215fc0d580930ab61c9c5ee8bcb0012029c00e8299003e01e46f1805d0d96022c05c8bdb0bae2d8c0f2824d00020182015c009003a029c00f80790afe06ac049855b0e4e0a646f1805d01820414365808b005600ec5ee804501722f6c03081e516c501862eb89bd1e320fac642404580122f2a01dc009011612b401d8b6117a22dd430d8bce807f00245dd403b874207645e18b5f0c362f0201ac009014e007c13a814508d60a941f783a100c50076004801d00d202b200fc009018204141f2401d8012069a005c03b17110026005803f01d6028401a8009003e011416e801d013e2e5200ec0eb001600d4004803f0142007c022801d012601ac02bc2dd17e501160718061001e027200ec03f0142007c004801d04f9007e01f80eb00ea0ecc28687d901f100760468009806a002c00485030a6214dc03a801d05ba0a6a004c035007e028400580eb003e0e14003800500121f6411089b10a1a011416e80930535011680586d5003b068401d8314801303ac1c280050012007c00580f90d46047c094834f008a015c00e840f015d015e075801f007e0e14002811f001203e41a78753006a002c0a2810101de0f1c021807b0dd2033421e800f00ae01bc5c78233045226aa037c72f0b7a103414889c0808b03ac1a780350016036c0a2810101de0334007845f021a0aca01ac03f01d600d46ca801f026500d604180350afe011413e40358e4e020c01f80a101d601cc10a81c50ea600d429c806e80e7020c01f80a101d6389c03780350ea60e1481380050132068a01ac00b04fa0fa401a82dd00e5027619b85d10139027e2e88bf680e7044c5f2406f81d639347738e48806b00d4037834105ba020c09a406f8016176c037808300e501be16e8083046900d6005806f006a17342ed82dd194e028c18a406f801601bc16e834080df35242ea8cd4806b0ab46a285d119a1002e01f80350016110c099400b807e028405580eb006a1d4c005806f038a072473e8215053e389c00f834e80df00fc050800b0e3e02ac041809f056600d406d814501d61d4c0fe812f00de04a40d782f91fa60cd2037c00b01d6) (ReplayFast.packedGroup 6 0x6e6d1800e8023000400888510002002c43784cf001e35ec6d180b70f862132008c00110fe002c43784cf001e3cd4026842b00fa0072007c00110be000400888810002003c43f800b10de166c3c08d610921003e000801110fe002c00f8045001e08fc119883710a205cc41f40118002002c00d804d001e052c0088837000220740cc885080230004005801b009a052c008881c803f000400f800b003601341ab815d04a5007e0008851001f0004005801b009a0d5c00f87af004603a4217800110fe10ac05d81a91a660004005887f085602ec00781a91a5d008e000800b10fe0d5c00f87af050e006c02682d700460bcc074842f0049008e000800b10de21fc2cd85911fa6220200fc001067e002c00d804d05ae21fc249860d01b2007c119815b004600c435f86bd0d721c1c368874506b60b14015831d0bea00b4014403180020cfc43f801f0466008c306800b0036013406c815b09260b5c4378513101e0bec0b18255031a1e5436686d1025a19bc16286330ade0672014c001067e21fc00f82330c1a002c00d804d01b2056c16b886f0d761af437686d1153e20dc01489731b42211a011c0010016006c02682d710fe118c437401f8002002c00d804d01b2183419f82d710fe21bc00f815b08c6000400f800b0036013406c860d09260cfc16b887f00460d6c36686d10d721bdc3378513101e04f416286010c660954757856f0665008e000887f0016006c026860d067e0b5c011402d8b22195c6d0884a803f0004005801b009a183419f82d710fe007c011c2fb0045007e000860d0016006c0268493067e0b5c43f886f003e12bc25984b709720ed419587010e121bdc6af86c10e8a1e041368513058a18cc10282550ade05840ce401f800221fc005801b009a00c411f883701b2183424982d710de007c2ea85d70c661d143a386f70dda00b2018c00110fe0914005801b009a03643068493067e0b5c43785990b26176c31987450d721bdc289880f027a058c12a85530a023aba016c029079200ae2528fca8053012c6aa40238a261ae43a2823c803f0004005801b009a183424982d710fe007c21583cd0bc1007e00080768037000c07880c1001600f2008c001001621bc43f859f009a0b5c6d3818b0096105c41f400b8002002c00d8001002221da00cc78d1d660502008c001003e008c008800b06ae00646ab818b0c21008e001800b003e0d5c03d401180022074000801f03d6136a005c001003e0d5c009800b01d200440788da1000a0b5c30b82d505e62e92008c01f01e20d5c008401f8002007c011885e804b10ac05d81a919d1008e00180250052008c066402981d200960018001004a2204076833102ea0d84022402580023cd40a288770926000443f842b1aae368441b87df1099007e00f8043002a04dc011c001022a0b7400dc18900cd0066000887f08160734049855900ca32aa00ac00105aa0082004c1bf0011001e00081ea800b000c1a98f9f00be04e40798371021d000e000802900060064249801510fe001c0778dab0036008c02888250ae600ac07680b301fe001468c81a7035a0f7c0484005800200a400a80250006020c0e58185000a3f0404880b11a3500ae0148003002a3b5401240238052000c00c8493065e0054012834b06ca000400d801510fe001c05980ff1a3a02446ab8837198e08ec412401b8002000c1978029002a009400385fb06c203dc07f8bdc802b00a40828003003203bc00a80210696124c001832f06ca02cc07f8e8f171100560008003003205240148f3501de124c30689451226013c197834b0976356400a8023128e015c485808d0562133c04240078002000c1978007010e0d346ca8d97005200942fd801b1be200e441b8001000604fc1b28605016603fc412800110fe001411d80911969001e00080030052041400c80ef000e00843068072800f00040018087069a0cbc1b280b31af63aa400c81491b2a365c07785fb11e637c474e80050122001a014c001020a000c00c80ef0ee500960008003020a03bc2ff802080470d7c001401b9ab2000a00ac00301de12fc6ab832f1e163564480827b11e605bc485400380020414001801501de006a010c021003203f403a40218c2e3cd40818b52802300440a2800100a5007e000885e803b1f8c426401b924200040a281551039005600084db028a052442f401180022072006c0ef001900261088c7c8003000400d80090026029c052805b008201540198011086205f2000c015000200ac049802100d61adc22287a2802b00040158093004201ac3938029003e002401180250062197400a801d05c203a417440238112051400f8009014e008c052402b8012007c09540238836044408b804702ca2ccc0308b34803f0004022802b0046000401084430112013400f80090532065c1c281f9007e00b2015c021003e002414c81c3070a365414b402380421d4c00f81c90002110c004829900fe065c018865d05c20ba2010c0090675006e00d8000803f0004004801b086e004c14c8de31ca600aa00ccf35028900361ed814f0265002e0788144800b3a640028145012e08ac05d8bd8800f018c5b04005800e06ac0028d6b1fc9001600280f103560e0a003c1ab0afe03c4002800700f20f6c13e4007800a03c413e807907b2022479a81ab001607f4067400580d2))) (q (ReplayFast.packedGroup 3 0xf40bb400d9b420cf40bd87d505e62e6c5ce82dd14d500160138013003e0064011817702b2003c006800501f601c200fc019003e1972013c01b0032248200fc33d004e062c6ab817b010e039c00f802901d202ec66340298c2e03ec66b402780362482012c02f017d006e003801b0289008e07481588017009c005401f84fe002a00ec37f001500060008ddc8037052400540038006132200cc15500150056116800a8023091c005400f80060062005c001001621bc007801101da2204267887f0b36006c42685f904ca1d743788dab009625cc43a40118002003c008888106623734000800f002222040ca81370029) (q (ReplayFast.packedGroup 2 0x5c197800901d2387c02480250039002600d807509260014007800d0012284447980451712004400a80391209002600d8005001e00341a5807509260cbc005890f06be23cc0228a3507162a9c004801c801f010c002400d8042006c128400b803612ec03a83e300410016002800b0176009c085800d0cba) (ReplayFast.packedGroup 1 0x7028a00046bd80048003034400280091b56005c21780130006002c00081148017004c05d80051b56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21590 : (runProg 6 (evenMask 217) (s21590,get4 s21590 0) p21590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h60 h63 h64 h68 h78 h80 h88 h100 h103 h106 h120 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s21590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1147 u88 88),(R Z5621 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2035,Z6952,Z2035,Z2035⟩,(R u106 Z2989 106)⟩,⟨⟨(R Z348 u103 103),(R (R Z4903 u63 63) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1356,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z1356,Z1356⟩,⟨Z2239,(R Z7576 u88 88),Z2239,Z2239⟩,Z3460⟩,⟨⟨Z560,(R (R Z5221 u63 63) u127 127),Z560,Z560⟩,⟨(R u29 Z1474 29),(R (R Z6720 u4 4) u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),(R Z7753 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3718⟩,⟨⟨Z931,Z5410,Z931,Z931⟩,⟨(R Z1737 u42 42),(R (R (R Z6818 u4 4) u68 68) u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),Z4080⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4785,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1200,Z1200⟩,⟨Z2055,(R Z7111 u88 88),Z2055,Z2055⟩,(R u60 Z3055 60)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4964,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1395,(R (R Z5992 u4 4) u68 68),Z1395,Z1395⟩,⟨(R u106 Z2281 106),(R Z7645 u88 88),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3531⟩,⟨⟨Z601,(R (R Z5267 u63 63) u127 127),Z601,Z601⟩,⟨(R u29 Z1502 29),(R (R Z6743 u4 4) u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z7803,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3774⟩,⟨⟨Z983,Z5452,Z983,Z983⟩,⟨Z1823,(R (R Z6834 u4 4) u68 68),Z1823,Z1823⟩,Z2754,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1217,(R Z5730 u103 103),Z1217,Z1217⟩,⟨(R u106 Z2176 106),(R Z7332 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3158⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R (R Z5001 u63 63) u127 127),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1421,Z6352,Z1421,Z1421⟩,⟨(R u109 Z2320 109),(R (R Z7666 u64 64) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3579⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5306 u63 63) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6766 u4 4) u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z7834,Z2575,Z2575⟩,Z3847⟩,⟨⟨Z1030,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1030,Z1030⟩,⟨Z1943,(R (R Z6851 u4 4) u68 68),Z1943,Z1943⟩,Z2810,(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R (R Z4860 u100 100) u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1309,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1309,Z1309⟩,⟨Z2213,(R Z7506 u88 88),Z2213,Z2213⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z539,Z5042,Z539,Z539⟩,⟨Z1444,Z6543,Z1444,Z1444⟩,⟨(R u109 Z2412 109),Z7698,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3644⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5351 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z6798 u4 4) u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2614 113),Z3879⟩,⟨⟨Z1101,(R (R Z5562 u103 103) u120 120),Z1101,Z1101⟩,⟨(R Z1971 u110 110),(R (R Z6867 u4 4) u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2861 u64 64),(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4750 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1158,Z1158⟩,⟨Z2039,(R Z6991 u64 64),Z2039,Z2039⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z352 u103 103),Z4932,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,(R (R Z5862 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2247,Z7608,Z2247,Z2247⟩,Z3491⟩,⟨⟨Z564,Z5242,Z564,Z564⟩,⟨(R u93 Z1485 93),(R (R Z6724 u4 4) u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z7775 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3724⟩,⟨⟨Z936,(R (R Z5417 u63 63) u127 127),Z936,Z936⟩,⟨Z1770,(R (R (R Z6822 u4 4) u68 68) u88 88),Z1770,Z1770⟩,(R u113 Z2713 113),Z4115⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4800,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1205,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1205,Z1205⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z7117 u64 64) u88 88),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u1 Z408 1),(R Z4975 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R (R Z6008 u4 4) u68 68),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z7651 u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3538⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z5279,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z6750 u4 4) u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R Z7811 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3813⟩,⟨⟨Z988,(R Z5460 u120 120),Z988,Z988⟩,⟨Z1830,(R (R Z6839 u4 4) u68 68),Z1830,Z1830⟩,Z2778,Z4336⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z4834 u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1221,(R Z5748 u120 120),Z1221,Z1221⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7337 u88 88),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨Z499,(R Z5008 u120 120),Z499,Z499⟩,⟨Z1425,Z6444,Z1425,Z1425⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7671 u88 88),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3596⟩,⟨⟨(R u16 Z782 16),Z5313,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1567 29),(R (R Z6771 u4 4) u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R Z7845 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3860⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R (R Z5502 u63 63) u127 127),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1948,(R (R (R Z6855 u4 4) u64 64) u68 68),Z1948,Z1948⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨Z308,Z4871,Z308,Z308⟩,⟨Z1327,(R Z5791 u103 103),Z1327,Z1327⟩,⟨Z2220,(R Z7530 u64 64),Z2220,Z2220⟩,Z3325⟩,⟨⟨Z544,(R Z5052 u120 120),Z544,Z544⟩,⟨Z1451,Z6608,Z1451,Z1451⟩,⟨(R u16 Z2448 16),Z7712,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5377 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6802 u4 4) u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2626,Z4007⟩,⟨⟨Z1114,Z5579,Z1114,Z1114⟩,⟨(R Z1976 u110 110),(R (R Z6872 u4 4) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2893,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,(R Z5648 u120 120),Z1186,Z1186⟩,⟨Z2043,Z7017,Z2043,Z2043⟩,Z3045⟩,⟨⟨(R u16 Z361 16),Z4940,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1383,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1383,Z1383⟩,⟨Z2251,(R Z7632 u64 64),Z2251,Z2251⟩,Z3500⟩,⟨⟨(R u16 Z571 16),(R Z5254 u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1490 93),(R (R Z6734 u4 4) u68 68),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),Z7782,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3758⟩,⟨⟨Z959,(R Z5433 u100 100),Z959,Z959⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z6826 u4 4) u68 68) u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2734,Z4211⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4808,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1209,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1209,Z1209⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7143,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4983 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z6024 u4 4) u68 68),Z1413,Z1413⟩,⟨(R u45 Z2305 45),(R Z7658 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3546⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z5284 u63 63) u127 127),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z6754 u4 4) u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2551 113),Z7819,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3825⟩,⟨⟨Z994,(R (R Z5469 u100 100) u120 120),Z994,Z994⟩,⟨(R Z1841 u4 4),(R (R Z6843 u4 4) u68 68),(R Z1841 u4 4),(R Z1841 u4 4)⟩,(R Z2782 u120 120),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R (R Z4848 u63 63) u127 127),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1260 29),(R (R Z5757 u100 100) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u106 Z2188 106) u110 110),Z7346,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u60 Z1429 60),(R Z6472 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,(R (R Z7677 u64 64) u88 88),Z2382,Z2382⟩,Z3616⟩,⟨⟨(R u16 Z786 16),(R Z5323 u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1590 93),(R (R Z6775 u4 4) u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2590 49),Z3866⟩,⟨⟨(R u93 Z1070 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,(R (R Z6859 u4 4) u68 68),Z1954,Z1954⟩,Z2844,(R Z4591 u103 103)⟩⟩,⟨⟨⟨Z323,(R Z4878 u103 103),Z323,Z323⟩,⟨Z1335,(R Z5807 u120 120),Z1335,Z1335⟩,⟨Z2229,Z7548,Z2229,Z2229⟩,Z3335⟩,⟨⟨Z548,(R Z5204 u120 120),Z548,Z548⟩,⟨(R Z1461 u124 124),Z6624,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2466,(R Z7731 u64 64),Z2466,Z2466⟩,Z3675⟩,⟨⟨Z900,Z5385,Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6808 u4 4) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z2645 60),Z4029⟩,⟨⟨Z1119,Z5587,Z1119,Z1119⟩,⟨Z1996,(R (R Z6876 u4 4) u68 68),Z1996,Z1996⟩,(R u113 Z2933 113),(R (R Z4732 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4780 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u88 88),Z5658,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,Z7066,Z2047,Z2047⟩,(R Z3049 u124 124)⟩,⟨⟨(R u16 Z368 16),(R (R Z4951 u63 63) u127 127),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1389,(R (R Z5976 u4 4) u68 68),Z1389,Z1389⟩,⟨(R u60 Z2262 60),(R Z7637 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3506⟩,⟨⟨(R u16 Z578 16),(R Z5260 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1497 93),(R (R Z6739 u4 4) u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),Z7797,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩,⟨⟨Z968,Z5441,Z968,Z968⟩,⟨(R Z1817 u103 103),(R (R Z6830 u4 4) u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2746,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4815,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1213,(R Z5715 u100 100),Z1213,Z1213⟩,⟨(R u106 Z2165 106),Z7168,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u78 Z486 78),(R Z4994 u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u60 Z1417 60),Z6148,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2310 45),(R Z7662 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3572⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z6758 u4 4) u68 68),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2555 113),Z7827,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3829⟩,⟨⟨Z1004,(R (R Z5480 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u109 Z1906 109),(R (R (R Z6847 u4 4) u64 64) u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2787,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4854,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z7370,Z2199,Z2199⟩,Z3306⟩,⟨⟨Z522,(R (R Z5028 u63 63) u127 127),Z522,Z522⟩,⟨(R u60 Z1433 60),Z6504,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2393 45),(R (R Z7684 u64 64) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3632⟩,⟨⟨(R u16 Z796 16),(R Z5336 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2604 113),Z3875⟩,⟨⟨(R u93 Z1083 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R (R Z6863 u4 4) u68 68),Z1962,Z1962⟩,Z2852,Z4615⟩⟩,⟨⟨⟨Z332,(R Z4894 u120 120),Z332,Z332⟩,⟨Z1348,(R (R Z5816 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2235,(R Z7567 u88 88),Z2235,Z2235⟩,Z3385⟩,⟨⟨Z556,Z5213,Z556,Z556⟩,⟨(R Z1465 u124 124),Z6676,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7736,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3686⟩,⟨⟨Z908,(R (R Z5393 u103 103) u120 120),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6812 u4 4) u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5607 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2031,(R (R (R Z6882 u4 4) u64 64) u68 68),Z2031,Z2031⟩,(R u60 Z2959 60),Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4743 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,Z5623,Z1148,Z1148⟩,⟨Z2036,(R Z6974 u88 88),Z2036,Z2036⟩,(R u106 Z2991 106)⟩,⟨⟨(R Z349 u103 103),Z4924,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1357,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1357,Z1357⟩,⟨Z2240,(R (R Z7577 u64 64) u88 88),Z2240,Z2240⟩,Z3463⟩,⟨⟨Z561,Z5230,Z561,Z561⟩,⟨(R u29 Z1477 29),(R (R Z6721 u4 4) u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z7754,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩,⟨⟨Z932,(R (R Z5411 u63 63) u127 127),Z932,Z932⟩,⟨(R u106 Z1755 106),(R (R (R Z6819 u4 4) u68 68) u88 88),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2682 49),(R Z4083 u100 100)⟩⟩,⟨⟨⟨Z88,Z4788,Z88,Z88⟩,⟨Z1202,Z5675,Z1202,Z1202⟩,⟨Z2071,(R Z7113 u88 88),Z2071,Z2071⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R (R Z4965 u63 63) u127 127),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1396,(R (R Z5996 u4 4) u68 68),Z1396,Z1396⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7646 u88 88),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3533⟩,⟨⟨Z607,(R Z5272 u100 100),Z607,Z607⟩,⟨(R u29 Z1504 29),(R (R Z6746 u4 4) u68 68),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z7804,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3793⟩,⟨⟨Z984,(R (R Z5453 u63 63) u127 127),Z984,Z984⟩,⟨Z1824,(R (R Z6835 u4 4) u68 68),Z1824,Z1824⟩,Z2757,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4828 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1218,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1218,Z1218⟩,⟨(R u106 Z2177 106),(R Z7334 u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z496 78),(R Z5002 u100 100),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1422 60),Z6420,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),(R Z7667 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3589⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5308 u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z6768 u4 4) u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R Z7836 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3854⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z5498 u63 63) u127 127),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1945,(R (R Z6852 u4 4) u68 68),Z1945,Z1945⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),Z4535⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z4864 u100 100) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1315,(R (R Z5784 u100 100) u120 120),Z1315,Z1315⟩,⟨Z2214,(R Z7507 u88 88),Z2214,Z2214⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z541,(R (R Z5046 u63 63) u127 127),Z541,Z541⟩,⟨Z1445,Z6572,Z1445,Z1445⟩,⟨(R u109 Z2421 109),Z7703,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5352,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),(R (R Z6799 u4 4) u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2615 113),Z3881⟩,⟨⟨Z1107,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1107,Z1107⟩,⟨(R Z1972 u110 110),(R (R (R Z6868 u4 4) u64 64) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2864 u64 64),(R (R (R Z4648 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R (R Z5642 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2040,Z6999,Z2040,Z2040⟩,(R u60 Z3007 60)⟩,⟨⟨Z353,(R Z4933 u120 120),Z353,Z353⟩,⟨Z1369,(R Z5864 u120 120),Z1369,Z1369⟩,⟨(R u60 Z2248 60),Z7614,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3495⟩,⟨⟨Z565,(R (R Z5246 u63 63) u127 127),Z565,Z565⟩,⟨(R u93 Z1486 93),(R (R Z6725 u4 4) u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z7777,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3733⟩,⟨⟨Z941,Z5420,Z941,Z941⟩,⟨Z1788,(R (R (R Z6823 u4 4) u68 68) u88 88),Z1788,Z1788⟩,(R u113 Z2714 113),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4802,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1206,Z5693,Z1206,Z1206⟩,⟨(R (R Z2080 u103 103) u120 120),Z7126,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4978 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,(R (R Z6012 u4 4) u68 68),Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R Z7653 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5280,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z6751 u4 4) u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z7813,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3818⟩,⟨⟨Z989,(R (R Z5463 u63 63) u127 127),Z989,Z989⟩,⟨Z1832,(R (R Z6840 u4 4) u68 68),Z1832,Z1832⟩,Z2779,Z4351⟩⟩,⟨⟨⟨Z247,Z4836,Z247,Z247⟩,⟨Z1222,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1222,Z1222⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7338 u88 88),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3183⟩,⟨⟨(R u106 Z501 106),Z5010,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1426 60),(R Z6460 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2331 45),(R Z7673 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩,⟨⟨(R u16 Z783 16),Z5316,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1580 93),(R (R Z6772 u4 4) u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),(R Z7851 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3861⟩,⟨⟨Z1042,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1042,Z1042⟩,⟨Z1949,(R (R Z6856 u4 4) u68 68),Z1949,Z1949⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z4559 u100 100) u103 103)⟩⟩,⟨⟨⟨Z309,(R Z4872 u120 120),Z309,Z309⟩,⟨Z1328,(R (R Z5792 u103 103) u120 120),Z1328,Z1328⟩,⟨Z2222,Z7535,Z2222,Z2222⟩,Z3328⟩,⟨⟨Z545,(R (R (R Z5053 u63 63) u120 120) u127 127),Z545,Z545⟩,⟨Z1453,Z6612,Z1453,Z1453⟩,⟨(R u16 Z2450 16),Z7716,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5378 u100 100) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6805 u4 4) u64 64) u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628,Z4015⟩,⟨⟨Z1116,(R (R Z5580 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1983,(R (R (R Z6873 u4 4) u64 64) u68 68),Z1983,Z1983⟩,(R u49 Z2895 49),(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4774 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1191,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1191,Z1191⟩,⟨Z2044,Z7020,Z2044,Z2044⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u16 Z362 16),Z4941,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1384,(R (R Z5956 u4 4) u68 68),Z1384,Z1384⟩,⟨(R u60 Z2252 60),(R Z7633 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3501⟩,⟨⟨(R u16 Z572 16),(R (R Z5257 u63 63) u127 127),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),(R (R Z6735 u4 4) u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z7790 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3759⟩,⟨⟨Z960,Z5434,Z960,Z960⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z6827 u4 4) u68 68) u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2737,Z4212⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4809 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1210,(R (R Z5707 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u109 Z2122 109),Z7154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4987 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R (R (R Z6028 u4 4) u64 64) u68 68),Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R (R Z7659 u64 64) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3547⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z5286 u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1531 93),(R (R Z6755 u4 4) u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R Z7822 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩,⟨⟨Z996,(R Z5471 u100 100),Z996,Z996⟩,⟨(R u45 Z1873 45),(R (R Z6844 u4 4) u68 68),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2783 u120 120),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R Z4849 u100 100),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1261 29),(R Z5759 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,Z7351,Z2189,Z2189⟩,(R Z3207 u110 110)⟩,⟨⟨Z512,(R Z5021 u103 103),Z512,Z512⟩,⟨Z1430,(R Z6476 u88 88),Z1430,Z1430⟩,⟨(R u45 Z2383 45),(R Z7678 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3617⟩,⟨⟨(R u16 Z787 16),Z5325,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),(R (R Z6777 u4 4) u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2591 49),Z3868⟩,⟨⟨(R u93 Z1076 93),(R Z5532 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R (R Z6860 u4 4) u68 68),Z1956,Z1956⟩,Z2846,Z4603⟩⟩,⟨⟨⟨Z328,(R (R Z4879 u103 103) u120 120),Z328,Z328⟩,⟨Z1343,Z5809,Z1343,Z1343⟩,⟨Z2230,Z7552,Z2230,Z2230⟩,Z3339⟩,⟨⟨Z550,(R (R Z5207 u63 63) u127 127),Z550,Z550⟩,⟨(R Z1462 u124 124),Z6644,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2467,(R Z7732 u64 64),Z2467,Z2467⟩,Z3677⟩,⟨⟨Z901,(R Z5386 u120 120),Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6809 u4 4) u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z2646 60),Z4031⟩,⟨⟨Z1120,(R (R Z5597 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1999,(R (R (R Z6877 u4 4) u64 64) u68 68),Z1999,Z1999⟩,(R u113 Z2934 113),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1197 u88 88),Z5661,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,Z7100,Z2048,Z2048⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z369,Z4955,Z369,Z369⟩,⟨Z1391,(R (R Z5980 u4 4) u68 68),Z1391,Z1391⟩,⟨(R u106 Z2269 106),(R Z7639 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3527⟩,⟨⟨(R u16 Z584 16),Z5262,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z6740 u4 4) u68 68),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2521 113),Z7798,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨Z969,(R (R Z5442 u63 63) u127 127),Z969,Z969⟩,⟨Z1819,(R (R Z6831 u4 4) u68 68),Z1819,Z1819⟩,Z2748,Z4231⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4821,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1214,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1214,Z1214⟩,⟨(R u106 Z2166 106),(R Z7169 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z488,Z4996,Z488,Z488⟩,⟨Z1418,Z6156,Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R Z7663 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3574⟩,⟨⟨Z724,Z5298,Z724,Z724⟩,⟨(R u93 Z1535 93),(R (R Z6759 u4 4) u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),Z7828,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3830⟩,⟨⟨Z1007,(R Z5483 u103 103),Z1007,Z1007⟩,⟨(R Z1920 u103 103),(R (R Z6848 u4 4) u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2791,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4855 u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u93 Z1292 93),(R Z5774 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z7374,Z2209,Z2209⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z530,(R Z5030 u103 103),Z530,Z530⟩,⟨Z1440,Z6508,Z1440,Z1440⟩,⟨(R u45 Z2395 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3633⟩,⟨⟨(R u16 Z797 16),Z5340,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1628 u64 64),(R (R Z6795 u4 4) u68 68),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2605 113),Z3876⟩,⟨⟨Z1091,(R (R Z5543 u100 100) u103 103),Z1091,Z1091⟩,⟨Z1963,(R (R Z6864 u4 4) u68 68),Z1963,Z1963⟩,Z2853,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨Z334,(R (R Z4897 u63 63) u127 127),Z334,Z334⟩,⟨Z1349,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1349,Z1349⟩,⟨Z2236,(R Z7570 u88 88),Z2236,Z2236⟩,Z3427⟩,⟨⟨Z557,Z5216,Z557,Z557⟩,⟨(R u29 Z1469 29),Z6695,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7738,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3688⟩,⟨⟨Z920,(R (R (R Z5396 u63 63) u103 103) u127 127),Z920,Z920⟩,⟨Z1712,(R (R Z6813 u4 4) u68 68),Z1712,Z1712⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5613 u100 100) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,(R (R (R Z6883 u4 4) u64 64) u68 68),Z2032,Z2032⟩,(R u60 Z2961 60),Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4747 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,(R (R Z5624 u63 63) u127 127),Z1154,Z1154⟩,⟨Z2037,(R Z6975 u88 88),Z2037,Z2037⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z350 u103 103),(R Z4927 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1359,(R (R Z5856 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2241,Z7598,Z2241,Z2241⟩,Z3488⟩,⟨⟨Z562,(R Z5231 u120 120),Z562,Z562⟩,⟨(R u29 Z1483 29),(R (R Z6722 u4 4) u68 68),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),Z7764,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3721⟩,⟨⟨Z933,(R Z5413 u120 120),Z933,Z933⟩,⟨(R Z1761 u100 100),(R (R (R Z6820 u4 4) u68 68) u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2705,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4798 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,Z5678,Z1203,Z1203⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z7114 u88 88),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z4968,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1402,(R (R Z6000 u4 4) u68 68),Z1402,Z1402⟩,⟨(R u45 Z2297 45),(R Z7647 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3534⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z5273 u100 100) u120 120),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z6747 u4 4) u64 64) u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R Z7807 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3794⟩,⟨⟨Z985,(R Z5454 u100 100),Z985,Z985⟩,⟨Z1826,(R (R Z6837 u4 4) u68 68),Z1826,Z1826⟩,Z2769,Z4319⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1219,(R (R Z5742 u63 63) u127 127),Z1219,Z1219⟩,⟨(R u106 Z2178 106),(R Z7335 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z497 78),Z5003,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u60 Z1423 60),Z6424,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),(R Z7668 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3591⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z5309 u63 63) u120 120) u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6769 u4 4) u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R Z7839 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3858⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5499 u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1946,(R (R Z6853 u4 4) u68 68),Z1946,Z1946⟩,(R (R Z2835 u120 120) u127 127),Z4547⟩⟩,⟨⟨⟨Z296,(R Z4866 u100 100),Z296,Z296⟩,⟨Z1316,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z1316,Z1316⟩,⟨Z2217,(R Z7508 u88 88),Z2217,Z2217⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z542,(R Z5047 u120 120),Z542,Z542⟩,⟨Z1447,Z6584,Z1447,Z1447⟩,⟨Z2435,Z7710,Z2435,Z2435⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5362 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6800 u4 4) u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2616 113),Z3983⟩,⟨⟨Z1108,(R Z5573 u120 120),Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R (R Z6869 u4 4) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2865 u64 64),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4770,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1170,Z5645,Z1170,Z1170⟩,⟨Z2041,Z7006,Z2041,Z2041⟩,(R u60 Z3009 60)⟩,⟨⟨(R u16 Z355 16),(R (R Z4936 u63 63) u127 127),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1370,(R (R (R Z5865 u63 63) u120 120) u127 127),Z1370,Z1370⟩,⟨Z2249,Z7628,Z2249,Z2249⟩,Z3496⟩,⟨⟨(R u16 Z566 16),Z5247,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1488 93),(R (R Z6726 u4 4) u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),Z7780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩,⟨⟨Z954,(R Z5427 u120 120),Z954,Z954⟩,⟨Z1789,(R (R (R Z6824 u4 4) u68 68) u88 88),Z1789,Z1789⟩,(R u113 Z2719 113),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4803 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1207,(R (R Z5697 u63 63) u127 127),Z1207,Z1207⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z7128,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z440 65),Z4979,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R (R Z6016 u4 4) u68 68),Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R Z7654 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3543⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5281 u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),(R (R (R Z6752 u4 4) u68 68) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z7816 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3823⟩,⟨⟨Z990,(R Z5464 u100 100),Z990,Z990⟩,⟨Z1835,(R (R Z6841 u4 4) u68 68),Z1835,Z1835⟩,Z2780,(R Z4356 u120 120)⟩⟩,⟨⟨⟨Z263,(R (R Z4837 u63 63) u127 127),Z263,Z263⟩,⟨Z1224,(R (R Z5752 u63 63) u127 127),Z1224,Z1224⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7341 u88 88),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3195⟩,⟨⟨(R u78 Z502 78),(R (R Z5011 u63 63) u127 127),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1427,(R Z6464 u88 88),Z1427,Z1427⟩,⟨(R u45 Z2332 45),(R Z7674 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3614⟩,⟨⟨(R u16 Z784 16),(R Z5317 u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1581 93),(R (R Z6773 u4 4) u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2588 49),Z3863⟩,⟨⟨(R u29 Z1044 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,(R (R Z6857 u4 4) u68 68),Z1950,Z1950⟩,Z2841,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z310,Z4874,Z310,Z310⟩,⟨Z1329,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1329,Z1329⟩,⟨Z2223,Z7536,Z2223,Z2223⟩,Z3331⟩,⟨⟨Z546,(R (R Z5056 u63 63) u127 127),Z546,Z546⟩,⟨Z1456,Z6616,Z1456,Z1456⟩,⟨(R u16 Z2453 16),(R Z7717 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3672⟩,⟨⟨Z883,(R Z5380 u100 100),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6806 u4 4) u68 68) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 Z2633 60),(R Z4019 u103 103)⟩,⟨⟨Z1117,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1117,Z1117⟩,⟨Z1984,(R (R Z6874 u4 4) u68 68),Z1984,Z1984⟩,(R u113 Z2921 113),(R (R (R Z4719 u63 63) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4776 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z5652 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2045,Z7059,Z2045,Z2045⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z363,(R Z4948 u120 120),Z363,Z363⟩,⟨Z1385,(R (R Z5960 u4 4) u68 68),Z1385,Z1385⟩,⟨(R u60 Z2259 60),(R Z7634 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3503⟩,⟨⟨Z575,(R Z5258 u100 100),Z575,Z575⟩,⟨(R u93 Z1493 93),(R (R (R Z6736 u4 4) u68 68) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z7791,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3760⟩,⟨⟨Z962,Z5438,Z962,Z962⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R (R Z6828 u4 4) u64 64) u68 68) u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2742,Z4219⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1211,(R Z5711 u100 100),Z1211,Z1211⟩,⟨(R u109 Z2128 109),Z7156,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z455 u77 77),(R (R Z4990 u63 63) u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1415,Z6120,Z1415,Z1415⟩,⟨(R u45 Z2307 45),(R Z7660 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3564⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z5287 u103 103),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z6756 u4 4) u68 68),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2553 113),Z7823,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3827⟩,⟨⟨Z998,(R (R (R Z5472 u63 63) u100 100) u127 127),Z998,Z998⟩,⟨(R u45 Z1879 45),(R (R Z6845 u4 4) u68 68),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2784 u120 120),Z4427⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4850,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u29 Z1267 29),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2197,(R Z7352 u64 64),Z2197,Z2197⟩,(R Z3208 u110 110)⟩,⟨⟨Z518,(R Z5025 u120 120),Z518,Z518⟩,⟨(R u60 Z1431 60),(R Z6480 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2384 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3619⟩,⟨⟨(R u16 Z794 16),Z5328,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1593 93),(R (R (R Z6778 u4 4) u64 64) u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2602 113),Z3873⟩,⟨⟨(R u93 Z1077 93),Z5537,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,(R (R Z6861 u4 4) u68 68),Z1957,Z1957⟩,Z2847,(R Z4607 u120 120)⟩⟩,⟨⟨⟨Z329,(R (R (R Z4882 u63 63) u103 103) u127 127),Z329,Z329⟩,⟨Z1344,(R (R Z5810 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2231,Z7562,Z2231,Z2231⟩,Z3341⟩,⟨⟨Z551,Z5208,Z551,Z551⟩,⟨(R Z1463 u124 124),Z6656,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2469,Z7733,Z2469,Z2469⟩,Z3680⟩,⟨⟨Z906,Z5388,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6810 u4 4) u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z2648 60),(R Z4035 u120 120)⟩,⟨⟨Z1121,(R Z5598 u100 100),Z1121,Z1121⟩,⟨Z2001,(R (R Z6879 u4 4) u68 68),Z2001,Z2001⟩,Z2946,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z4783 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),(R (R Z5662 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2049,(R Z7106 u64 64),Z2049,Z2049⟩,(R Z3051 u127 127)⟩,⟨⟨(R u16 Z373 16),Z4960,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1392,(R (R (R Z5984 u4 4) u68 68) u88 88),Z1392,Z1392⟩,⟨(R u106 Z2272 106),(R Z7641 u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3528⟩,⟨⟨(R Z589 u4 4),(R Z5264 u120 120),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1500,(R (R Z6741 u4 4) u68 68),Z1500,Z1500⟩,⟨Z2522,Z7799,Z2522,Z2522⟩,Z3765⟩,⟨⟨Z972,(R Z5444 u100 100),Z972,Z972⟩,⟨Z1820,(R (R Z6832 u4 4) u68 68),Z1820,Z1820⟩,Z2749,Z4235⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4822 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1215,(R Z5717 u103 103),Z1215,Z1215⟩,⟨(R u106 Z2170 106),(R Z7286 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u106 Z489 106),Z4997,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1419,(R Z6245 u88 88),Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z7664 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3575⟩,⟨⟨Z750,(R (R Z5302 u63 63) u127 127),Z750,Z750⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z6760 u4 4) u68 68),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2557 113),(R Z7832 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3831⟩,⟨⟨Z1017,(R (R Z5484 u103 103) u120 120),Z1017,Z1017⟩,⟨Z1924,(R (R Z6849 u4 4) u68 68),Z1924,Z1924⟩,Z2797,(R Z4516 u100 100)⟩⟩,⟨⟨⟨Z289,Z4857,Z289,Z289⟩,⟨(R u93 Z1293 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,(R Z7387 u64 64),Z2211,Z2211⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z531,(R (R Z5032 u103 103) u120 120),Z531,Z531⟩,⟨Z1441,(R Z6532 u64 64),Z1441,Z1441⟩,⟨(R u45 Z2397 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5341,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,(R (R Z6796 u4 4) u68 68),Z1645,Z1645⟩,(R u113 Z2612 113),Z3877⟩,⟨⟨Z1095,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1095,Z1095⟩,⟨Z1966,(R (R Z6865 u4 4) u68 68),Z1966,Z1966⟩,Z2856,(R (R Z4635 u103 103) u120 120)⟩⟩,⟨⟨⟨Z340,(R Z4899 u120 120),Z340,Z340⟩,⟨Z1353,(R (R Z5828 u103 103) u120 120),Z1353,Z1353⟩,⟨Z2237,(R Z7571 u88 88),Z2237,Z2237⟩,Z3434⟩,⟨⟨Z558,(R Z5218 u120 120),Z558,Z558⟩,⟨(R u29 Z1470 29),(R (R Z6718 u4 4) u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7747 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3689⟩,⟨⟨Z921,(R (R Z5407 u63 63) u127 127),Z921,Z921⟩,⟨Z1725,(R (R Z6814 u4 4) u68 68),Z1725,Z1725⟩,(R (R Z2678 u100 100) u124 124),Z4055⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z5616 u63 63) u100 100) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2033,(R Z6889 u88 88),Z2033,Z2033⟩,(R Z2971 u42 42),Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4749,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,(R Z5627 u103 103),Z1155,Z1155⟩,⟨Z2038,(R (R Z6981 u64 64) u88 88),Z2038,Z2038⟩,Z2999⟩,⟨⟨(R Z351 u103 103),(R Z4929 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1360,(R (R (R Z5859 u63 63) u120 120) u127 127),Z1360,Z1360⟩,⟨Z2242,Z7606,Z2242,Z2242⟩,Z3489⟩,⟨⟨Z563,(R (R Z5234 u63 63) u127 127),Z563,Z563⟩,⟨(R u93 Z1484 93),(R (R Z6723 u4 4) u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z7770,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3722⟩,⟨⟨Z934,(R (R (R Z5414 u63 63) u120 120) u127 127),Z934,Z934⟩,⟨Z1765,(R (R (R Z6821 u4 4) u68 68) u88 88),Z1765,Z1765⟩,(R u113 Z2708 113),(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1204,(R (R Z5679 u63 63) u127 127),Z1204,Z1204⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z7116 u88 88),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4973,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1407,(R (R Z6004 u4 4) u68 68),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z7648 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3536⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R (R Z5276 u63 63) u100 100) u127 127),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z6748 u4 4) u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z7808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3801⟩,⟨⟨Z986,Z5455,Z986,Z986⟩,⟨Z1829,(R (R (R Z6838 u4 4) u64 64) u68 68),Z1829,Z1829⟩,Z2770,Z4327⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4830 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1220,(R (R Z5746 u63 63) u127 127),Z1220,Z1220⟩,⟨(R u106 Z2182 106),(R Z7336 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z5004 u103 103),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1424,Z6432,Z1424,Z1424⟩,⟨(R u109 Z2325 109),(R Z7669 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3594⟩,⟨⟨(R Z776 u77 77),(R (R Z5312 u63 63) u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1565 29),(R (R Z6770 u4 4) u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),(R Z7842 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3859⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5501,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1947,(R (R Z6854 u4 4) u68 68),Z1947,Z1947⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z300,(R (R (R Z4867 u63 63) u100 100) u127 127),Z300,Z300⟩,⟨Z1322,(R (R (R Z5788 u63 63) u100 100) u127 127),Z1322,Z1322⟩,⟨Z2219,(R (R Z7511 u64 64) u88 88),Z2219,Z2219⟩,Z3318⟩,⟨⟨Z543,(R (R Z5050 u63 63) u127 127),Z543,Z543⟩,⟨Z1450,Z6604,Z1450,Z1450⟩,⟨(R u16 Z2442 16),(R Z7711 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5369 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6801 u4 4) u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2617 113),Z3991⟩,⟨⟨Z1111,(R (R Z5576 u63 63) u127 127),Z1111,Z1111⟩,⟨(R Z1975 u110 110),(R (R Z6870 u4 4) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z2866 u64 64),Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4772,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,(R (R Z5646 u63 63) u127 127),Z1172,Z1172⟩,⟨Z2042,Z7007,Z2042,Z2042⟩,Z3015⟩,⟨⟨Z357,Z4939,Z357,Z357⟩,⟨Z1380,(R (R Z5868 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u60 Z2250 60),(R Z7629 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3498⟩,⟨⟨Z569,Z5253,Z569,Z569⟩,⟨(R u93 Z1489 93),(R (R (R Z6730 u4 4) u64 64) u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R Z7781 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨Z957,(R (R Z5430 u63 63) u127 127),Z957,Z957⟩,⟨Z1811,(R (R (R Z6825 u4 4) u68 68) u88 88),Z1811,Z1811⟩,(R u113 Z2720 113),Z4195⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4804,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1208,(R (R Z5701 u63 63) u127 127),Z1208,Z1208⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7138,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4980,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R (R Z6020 u4 4) u68 68),Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R Z7655 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3545⟩,⟨⟨(R u78 Z714 78),Z5283,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z6753 u4 4) u68 68),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2550 113),Z7818,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3824⟩,⟨⟨Z993,(R (R Z5465 u100 100) u103 103),Z993,Z993⟩,⟨Z1839,(R (R Z6842 u4 4) u68 68),Z1839,Z1839⟩,(R Z2781 u120 120),Z4363⟩⟩,⟨⟨⟨(R u78 Z275 78),(R Z4841 u103 103),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u29 Z1255 29),(R (R Z5753 u100 100) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7344,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3199⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R Z5017 u100 100) u120 120),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u60 Z1428 60),(R Z6468 u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2337 45),(R Z7676 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3615⟩,⟨⟨(R u16 Z785 16),Z5318,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1582 93),(R (R Z6774 u4 4) u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2589 49),Z3864⟩,⟨⟨(R u29 Z1057 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1951,(R (R Z6858 u4 4) u68 68),Z1951,Z1951⟩,Z2843,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z320,(R (R Z4875 u63 63) u127 127),Z320,Z320⟩,⟨Z1330,(R (R Z5806 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2224,Z7547,Z2224,Z2224⟩,Z3333⟩,⟨⟨Z547,Z5197,Z547,Z547⟩,⟨Z1460,Z6620,Z1460,Z1460⟩,⟨(R Z2456 u64 64),Z7719,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3674⟩,⟨⟨Z894,(R (R (R Z5381 u63 63) u100 100) u127 127),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6807 u4 4) u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u60 Z2639 60),Z4027⟩,⟨⟨Z1118,(R (R Z5586 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1987,(R (R Z6875 u4 4) u68 68),Z1987,Z1987⟩,(R u113 Z2928 113),(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4779,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u88 88),(R Z5653 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,Z7061,Z2046,Z2046⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u16 Z367 16),Z4950,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1388,(R (R Z5968 u4 4) u68 68),Z1388,Z1388⟩,⟨(R u60 Z2261 60),(R Z7635 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3505⟩,⟨⟨(R u16 Z577 16),Z5259,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1495 93),(R (R Z6738 u4 4) u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),Z7792,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3761⟩,⟨⟨Z967,(R Z5439 u120 120),Z967,Z967⟩,⟨(R Z1815 u100 100),(R (R Z6829 u4 4) u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2743,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4812 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1212,(R (R Z5713 u100 100) u120 120),Z1212,Z1212⟩,⟨(R u106 Z2164 106),Z7163,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z459,Z4991,Z459,Z459⟩,⟨Z1416,(R Z6124 u88 88),Z1416,Z1416⟩,⟨(R u45 Z2309 45),(R Z7661 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3566⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R Z5288 u103 103) u120 120),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1533 93),(R (R Z6757 u4 4) u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R Z7826 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3828⟩,⟨⟨Z1002,Z5476,Z1002,Z1002⟩,⟨(R u109 Z1905 109),(R (R Z6846 u4 4) u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2786 u120 120),Z4463⟩⟩,⟨⟨⟨Z285,(R Z4851 u103 103),Z285,Z285⟩,⟨(R u93 Z1281 93),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z7359,Z2198,Z2198⟩,(R Z3209 u110 110)⟩,⟨⟨Z519,Z5027,Z519,Z519⟩,⟨(R u60 Z1432 60),(R Z6488 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2386 45),(R Z7683 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩,⟨⟨(R u16 Z795 16),Z5329,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1606,(R (R Z6793 u4 4) u68 68),Z1606,Z1606⟩,(R u113 Z2603 113),Z3874⟩,⟨⟨(R u93 Z1082 93),(R Z5538 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,(R (R (R Z6862 u4 4) u64 64) u68 68),Z1960,Z1960⟩,Z2850,(R Z4608 u120 120)⟩⟩,⟨⟨⟨Z331,(R (R Z4893 u63 63) u127 127),Z331,Z331⟩,⟨Z1347,(R (R (R Z5813 u63 63) u120 120) u127 127),Z1347,Z1347⟩,⟨Z2232,(R Z7566 u64 64),Z2232,Z2232⟩,Z3363⟩,⟨⟨Z555,Z5211,Z555,Z555⟩,⟨(R Z1464 u124 124),Z6673,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2478,Z7734,Z2478,Z2478⟩,Z3684⟩,⟨⟨Z907,(R (R Z5389 u63 63) u127 127),Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6811 u4 4) u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2651,Z4043⟩,⟨⟨Z1140,Z5599,Z1140,Z1140⟩,⟨Z2030,(R (R (R Z6880 u4 4) u64 64) u68 68),Z2030,Z2030⟩,(R u60 Z2950 60),Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1199 u88 88),(R (R Z5668 u100 100) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,(R Z7110 u88 88),Z2050,Z2050⟩,(R u60 Z3054 60)⟩,⟨⟨Z383,(R Z4962 u120 120),Z383,Z383⟩,⟨Z1394,(R (R Z5988 u4 4) u68 68),Z1394,Z1394⟩,⟨Z2275,(R Z7643 u88 88),Z2275,Z2275⟩,Z3530⟩,⟨⟨Z594,Z5266,Z594,Z594⟩,⟨(R u29 Z1501 29),(R (R Z6742 u4 4) u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z7801,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3773⟩,⟨⟨Z979,Z5445,Z979,Z979⟩,⟨Z1821,(R (R Z6833 u4 4) u68 68),Z1821,Z1821⟩,Z2750,Z4247⟩⟩,⟨⟨⟨Z218,(R (R Z4825 u63 63) u127 127),Z218,Z218⟩,⟨Z1216,(R (R Z5724 u63 63) u127 127),Z1216,Z1216⟩,⟨(R u106 Z2171 106),(R Z7320 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u78 Z491 78),Z5000,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1420 60),(R Z6247 u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R Z7665 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3578⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5303 u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z6763 u4 4) u64 64) u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z7833,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3842⟩,⟨⟨Z1024,(R Z5486 u103 103),Z1024,Z1024⟩,⟨Z1936,(R (R Z6850 u4 4) u68 68),Z1936,Z1936⟩,Z2806,Z4519⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z4858 u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1304,(R (R Z5779 u100 100) u120 120),Z1304,Z1304⟩,⟨Z2212,(R Z7505 u88 88),Z2212,Z2212⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z536,(R (R (R Z5035 u63 63) u103 103) u127 127),Z536,Z536⟩,⟨Z1442,Z6541,Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R Z7696 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5347,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6797 u4 4) u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2613 113),Z3878⟩,⟨⟨Z1096,(R Z5555 u120 120),Z1096,Z1096⟩,⟨Z1969,(R (R Z6866 u4 4) u68 68),Z1969,Z1969⟩,Z2859,(R (R Z4636 u103 103) u120 120)⟩⟩,⟨⟨⟨Z343,(R (R (R Z4900 u63 63) u120 120) u127 127),Z343,Z343⟩,⟨Z1355,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1355,Z1355⟩,⟨Z2238,(R Z7574 u88 88),Z2238,Z2238⟩,Z3439⟩,⟨⟨Z559,Z5220,Z559,Z559⟩,⟨(R u29 Z1473 29),(R (R (R Z6719 u4 4) u68 68) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2487 u80 80) u110 110),Z7749,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3716⟩,⟨⟨Z930,(R Z5408 u120 120),Z930,Z930⟩,⟨(R Z1736 u42 42),(R (R (R Z6817 u4 4) u64 64) u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),Z4056⟩,⟨⟨(R Z1145 u88 88),Z5620,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2034,Z6893,Z2034,Z2034⟩,(R u106 Z2978 106),(R Z4741 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21590 ok21590)
