import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s27250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908816) (lf 57349) (lf 57349)) (node (lf 15637880969) (lf 1130493675550572552) (lf 15637880969) (lf 15637880969)) (node (lf 1925323) (lf 8707502788712033533960) (lf 1925323) (lf 1925323)) (node (lf 131957436268718) (lf 9076689904751377694788) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 900799099506311300) (lf 98966650126366) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920813158069854226) (lf 972862741193359374) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804250415255) (lf 9395896332) (lf 135804250415255) (lf 135804250415255)) (lf 1711436585662906428)) (node (node (lf 79724123619464) (lf 8855392013067104190508) (lf 79724123619464) (lf 79724123619464)) (node (lf 516147) (lf 13288824902) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 8707908119275567382548) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 253979) (lf 117659958689846) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 140754334187576) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 130855037943876) (lf 7449927751) (lf 7449927751)) (lf 3277173))) (node (node (node (lf 1409392645) (lf 7379472334386467536924) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 1130537656016338952) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843385361) (lf 118756383326216) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 8560262136579375169606) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731940491) (lf 8855301933377975222302) (lf 9731940491) (lf 9731940491)) (node (lf 101716973740181) (lf 1130494775867523092) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 101164599672846) (lf 5973401673) (lf 5973401673)) (lf 141304157438144)) (node (node (lf 5704687637) (lf 8855256906177794457646) (lf 5704687637) (lf 5704687637)) (node (lf 2056347) (lf 747687708499165220) (lf 2056347) (lf 2056347)) (node (lf 141302345474265) (lf 7305658333195195957270) (lf 141302345474265) (lf 141302345474265)) (lf 3522881)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858438) (lf 108862053679174) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908841) (lf 16509747280) (lf 1908841) (lf 1908841)) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154436111) (lf 882790748511567884) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 7969822176946659196936) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 8707908156658962727000) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 25840603766799) (lf 8855392005370522796062) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508519) (lf 1130537656821645332) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 675621313334919188) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 2080563219) (lf 7896026217641687826484) (lf 2080563219) (lf 2080563219)) (node (lf 16980123837) (lf 882796796832153638) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 108862657576996) (lf 1990885) (lf 1990885)) (lf 3293521)) (node (node (lf 1315106070263537668) (lf 116561655005256) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729796874311) (lf 138004547862608) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 135255903092846) (lf 7449976939) (lf 7449976939)) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 8855446047466539712540) (lf 10134610055) (lf 10134610055)) (node (lf 4362461229) (lf 698139315632504846) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406084) (lf 1071931485487497224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298262528114529304756)) (node (node (lf 783713206245908614) (lf 9297942734051098345516) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7010591510958326464662) (lf 1044920335768289302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 7231871355800711905300) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 963870385950048390) (lf 138550545711156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516127) (lf 1130538757541249062) (lf 516127) (lf 516127)) (node (lf 15906709733) (lf 135251071254566) (lf 15906709733) (lf 15906709733)) (lf 3260771)) (node (node (lf 15503581351) (lf 123159530176596) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 1130534363923857512) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517101) (lf 1071947978161913894) (lf 16980517101) (lf 16980517101)) (lf 95667175669776)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (node (lf 1044936279761125512) (lf 1130504670667014152) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15906463885) (lf 82472499068936) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946281) (lf 1071964470836330564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 9297969747952281223198) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1071941932995690510) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 738667310071709708) (lf 135804653068439) (lf 135804653068439)) (lf 9445872513900345131196)) (node (node (lf 1543675923) (lf 117659287601196) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 16846094424) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 101165136543766) (lf 778327) (lf 778327)) (lf 3391797)) (node (node (lf 1269899) (lf 116560447045686) (lf 1269899) (lf 1269899)) (node (lf 11953940565910847266820) (lf 138001863278660) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6912794663) (lf 13288210502) (lf 6912794663) (lf 6912794663)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 95667980976156) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 698136016963354636) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271052884049936) (lf 134149546344456) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 140753663541480) (lf 1044953867785797712) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 95117487743109) (lf 7822320294045380313118) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 1130511268542185492) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509781) (lf 134149948997646) (lf 123709622509781) (lf 123709622509781)) (lf 3162371)) (node (node (lf 117110136283283) (lf 109962840309806) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 891802896575283236) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 8707745990788493377558) (lf 140752589668572) (lf 140752589668572)) (lf 3227973)) (node (node (lf 10551960982613777399822) (lf 7896161332227578953792) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127008023044231) (lf 1044943975603830854) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621353597059760200) (lf 130856380121176) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 7822320292945868685340) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 85221547048972) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 8560172030501967134728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724936101521842143284)) (node (node (lf 9961448981879765196806) (lf 8855401012569777553438) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93694038668630720082395158) (lf 738675561106538518) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 107762072190996) (lf 1810587) (lf 1810587)) (lf 3162383)) (node (node (lf 30238650327059) (lf 105565196386356) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992669) (lf 91269867634726) (lf 12684992669) (lf 12684992669)) (node (lf 133056612319460) (lf 129753378816036) (lf 133056612319460) (lf 133056612319460)) (lf 3424599)) (node (node (lf 12148056197) (lf 117661971955796) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 135250333057104) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 17181884534) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94567664025616))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (node (lf 7583834159) (lf 16845488142) (lf 7583834159) (lf 7583834159)) (node (lf 1761367) (lf 8707836055084459556872) (lf 1761367) (lf 1761367)) (lf 13798700558169410289718)) (node (node (lf 1140973581) (lf 100067101294636) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 1130534358420930582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 828743700665794580) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 5972877333) (lf 131953475846196) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 891813891691561016) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 12348686392) (lf 16443613413) (lf 16443613413)) (lf 3228009)) (node (node (lf 100617059360903) (lf 138552827412566) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1130534364192292972) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 8707908129171172032550) (lf 139104127590573) (lf 139104127590573)) (lf 8855301925681393827856)))) (node (node (node (node (lf 1204359) (lf 7379409283991684235292) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 85221278613512) (lf 3154485291) (lf 3154485291)) (node (lf 15906611341) (lf 7969669054559328321544) (lf 15906611341) (lf 15906611341)) (node (lf 7584211049) (lf 8781623064364780814404) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155085) (lf 7896026205547059920926) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1130538755930636302) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 9003056020057410568204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210014640521278)) (node (node (lf 12013723795) (lf 9298239971626505338924) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 15973179502) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 118757322850326) (lf 15101321375) (lf 15101321375)) (lf 3506487)) (node (node (lf 10478164998020038606868) (lf 9298122883533751631926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13490495621) (lf 1130531062973005892) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 130855172161606) (lf 15638257831) (lf 15638257831)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 7379508363183486566428) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674276) (lf 10403020812) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 7969732104954111623176) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 1108004263508508752) (lf 16443662547) (lf 16443662547))) (node (node (lf 11611021453) (lf 109961766567966) (lf 11611021453) (lf 11611021453)) (node (lf 9002857885867424759972) (lf 137998642053140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687700) (lf 747675608838094862) (lf 123159866687700) (lf 123159866687700)) (lf 3416479)) (node (node (lf 117110136283269) (lf 138550143057966) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 1130531060825522212) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 1062931982679932950) (lf 876645) (lf 876645)) (lf 3211591)) (node (node (lf 999886538786652302) (lf 123158187999296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035945575462789254) (lf 1130534361642156102) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175145191) (lf 129757942218856) (lf 16175145191) (lf 16175145191)) (lf 7822122127965194256400))) (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 1044920335097200652) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530389) (lf 7969885227341442498568) (lf 119311307530389) (lf 119311307530389)) (lf 139104664461525)) (node (node (lf 96216999387271) (lf 9298239963929923944478) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730988573316399126) (lf 1130504671606538262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 127553281785876) (lf 1826971) (lf 1826971)) (lf 3424537)) (node (node (lf 118209782145171) (lf 7822320306140008218676) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 1044926383417786406) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 17181212708) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1130531064315183192) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788193594314408036) (lf 9002902910864219226148) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 94567664025616))) (node (node (node (lf 9740205138888510980100) (lf 7822194193255813709854) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7583670289) (lf 1130494775464869902) (lf 7583670289) (lf 7583670289)) (node (lf 65426780905495) (lf 9003074032256896827400) (lf 65426780905495) (lf 65426780905495)) (lf 135805928128694)) (node (node (lf 5435957263) (lf 9298023798844391161900) (lf 5435957263) (lf 5435957263)) (node (lf 3825655861) (lf 11007123492) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 9002893894868871446548) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 3825377289) (lf 105565330604086) (lf 3825377289) (lf 3825377289)) (node (lf 1441187619047702584) (lf 972878684984377400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 130854232637496) (lf 16443547813) (lf 16443547813)) (lf 3195245)) (node (node (lf 11208532105) (lf 138554572243056) (lf 11208532105) (lf 11208532105)) (node (lf 128107668906121) (lf 1108016360619688046) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 972878680488017976) (lf 1957999) (lf 1957999)) (lf 8265042144118633463824)))) (node (node (node (node (lf 872488965) (lf 8855148809891132719132) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 1130533257969762312) (lf 11745452171) (lf 11745452171)) (node (lf 129757137682572) (lf 101164197019656) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584161873) (lf 1062958370958999622) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652997285959254020) (lf 9297978755151535980574) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987297813) (lf 16845537300) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1153002877996924942) (lf 1777753) (lf 1777753)) (lf 141304224555201)) (node (node (lf 1946329107) (lf 7379517380278345973806) (lf 1946329107) (lf 1946329107)) (node (lf 1466523) (lf 16510050422) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 135249997512726) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375425)) (node (node (lf 990878240020267148) (lf 109964048269376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 1098986071620747332) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577781959) (lf 15570108496) (lf 16577781959) (lf 16577781959)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 7084369465202851627036) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 747682759690207244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 7969741112153366380552) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 1108013059601662032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611119757) (lf 131951999451166) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424645268) (lf 1130531059751780372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 972855590743834638) (lf 778333) (lf 778333)) (lf 3178761)) (node (node (lf 954862087049461892) (lf 8855446057362144362542) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107741) (lf 1130537657895387172) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 1153052356557783062) (lf 942187) (lf 942187)) (lf 3244363)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 118757658394704) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 17181769832) (lf 15638241481) (lf 15638241481)) (lf 6346391609265000529936))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 1098963530625744908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307415701) (lf 9002902895471056437256) (lf 119311307415701) (lf 119311307415701)) (lf 1135041812513980628)) (node (node (lf 6420178585566483398790) (lf 95669054717996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 1130512368188047382) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 17181081620) (lf 2056395) (lf 2056395)) (lf 3440925)) (node (node (lf 118209782145159) (lf 116560312827956) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 1130534359494672422) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 118758396592166) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 1324114369164140550) (lf 138554572243056) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933703852041) (lf 1130537661385048152) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639725) (lf 882796791798988838) (lf 139104127639725) (lf 139104127639725)) (lf 95667175669776))) (node (node (node (lf 9731907717) (lf 95668115193886) (lf 9731907717) (lf 9731907717)) (node (lf 1369155863667130384) (lf 891797947900542990) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 135804653084887) (lf 90169349013516) (lf 135804653084887) (lf 135804653084887)) (lf 2072827)) (node (node (lf 5435957257) (lf 116559775957036) (lf 5435957257) (lf 5435957257)) (node (lf 12416639157) (lf 12349300792) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 1062930883168305172) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 1261056277933637652) (lf 8265042165009354391606) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1153027620231151800) (lf 1071957876786708536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 13153992772) (lf 7986815079) (lf 7986815079)) (lf 3211631)) (node (node (lf 15637733513) (lf 698139315229851656) (lf 15637733513) (lf 15637733513)) (node (lf 8560262138234951729288) (lf 76974940848136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192058031) (lf 8707836081472738623544) (lf 132507192058031) (lf 132507192058031)) (lf 131951059927056))))) (node (node (node (node (node (lf 90117) (lf 117657408552976) (lf 90117) (lf 90117)) (node (lf 101166211170440) (lf 747682759421771784) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663115) (lf 81372987424776) (lf 1663115) (lf 1663115)) (node (lf 131957436235950) (lf 972885277557784644) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1006739467) (lf 7822230222052832739358) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 1044920335231418382) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (lf 1711436585126035516)) (node (node (lf 9731948684) (lf 116559775957036) (lf 9731948684) (lf 9731948684)) (node (lf 11584834534455200006170) (lf 16845946950) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338135) (lf 9003074038853966594068) (lf 6510338135) (lf 6510338135)) (lf 3211569)) (node (node (lf 1286299) (lf 131953610063926) (lf 1286299) (lf 1286299)) (node (lf 1459221260487163973) (lf 891820488761327684) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 7449927719) (lf 134153572876356) (lf 7449927719) (lf 7449927719)) (lf 3342709))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 3020201997) (lf 1107970729612066824) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 127552476479496) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 8707836089169320017990) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537246859) (lf 105563719991326) (lf 10537246859) (lf 10537246859)) (node (lf 134702322573461) (lf 828747553519894548) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 9530114062) (lf 6510288981) (lf 6510288981)) (lf 1157563658807279808)) (node (node (lf 46732801187861) (lf 100067235512366) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150015983770) (lf 828752501791981604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 7305739397988488773654) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 10551816850382935736334) (lf 131954281152576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1468229559387742214) (lf 138001997496390) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13282160193960349040712) (lf 2097232) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3383707))) (node (node (node (lf 1105927) (lf 7822284264148849655836) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 1130511268005314572) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610181) (lf 8707691939896383438856) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 8781695132953935151192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603750411) (lf 116558836432926) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 1130538756333289492) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 90169885884436) (lf 1810643) (lf 1810643)) (lf 3178765)) (node (node (lf 3691241495) (lf 8855256909476329340980) (lf 3691241495) (lf 3691241495)) (node (lf 12685058221) (lf 1130511269750145062) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 11006509092) (lf 1925351) (lf 1925351)) (lf 3277139)) (node (node (lf 10773348927599370608644) (lf 117661166649416) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 44535120453641) (lf 130852286480464) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 17181818990) (lf 16040960235) (lf 16040960235)) (lf 6420241635954756255760))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (node (lf 3154485265) (lf 698140415144149006) (lf 3154485265) (lf 3154485265)) (node (lf 8117540287063797563540) (lf 1098953083654373384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041811574325428)) (node (node (lf 783713206178758790) (lf 8855247897879028072492) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 1130531059885998102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 7305658332095684329492) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 963870386419851398) (lf 116560312827956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 140748629696550) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 17181229094) (lf 16443580645) (lf 16443580645)) (lf 3342691)) (node (node (lf 12282290311) (lf 131955623329876) (lf 12282290311) (lf 12282290311)) (node (lf 110514274869385) (lf 1130537662458789992) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 1098969576328790054) (lf 139104396091565) (lf 139104396091565)) (lf 98965710602256)))) (node (node (node (node (lf 1138821) (lf 6641539521041959993372) (lf 1138821) (lf 1138821)) (node (lf 127555698213000) (lf 882790748243132424) (lf 127555698213000) (lf 127555698213000)) (node (lf 15906611397) (lf 6124994647185017716744) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946257) (lf 1098986069003206724) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 7084369466302363254814) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 1130534357884059662) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 9002902897670079692812) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345000124)) (node (node (lf 10134659219) (lf 8855446056262632734764) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 15570526312) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 107762206408726) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 33537050976269) (lf 8265105215404137693238) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487139332) (lf 972885282054144068) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040927463) (lf 118760544075846) (lf 16040927463) (lf 16040927463)) (lf 3277175))) (node (node (node (lf 4630814725) (lf 95667980976156) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 698139315498287116) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271053890756624) (lf 135249057988616) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 140753663525096) (lf 1062968266563715152) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731940485) (lf 7896107270340352737310) (lf 9731940485) (lf 9731940485)) (node (lf 134702591025301) (lf 891797948303196180) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441764553) (lf 135249460641806) (lf 119311441764553) (lf 119311441764553)) (lf 3195139)) (node (node (lf 99516339626117) (lf 117659421818926) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 1130512369127571492) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668568) (lf 7969885235038023893014) (lf 140752589668568) (lf 140752589668568)) (lf 3293509)) (node (node (lf 105014031999119) (lf 116561118134336) (lf 105014031999119) (lf 105014031999119)) (node (lf 126458200129735) (lf 1130531063107223622) (lf 126458200129735) (lf 126458200129735)) (node (lf 1621357445551800392) (lf 134154915053656) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 137998105182220) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 8707745983091911983112) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664576213)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 1130493676490096662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 108861583835156) (lf 1827027) (lf 1827027)) (lf 3244303)) (node (node (lf 47832447049751) (lf 7822284277342989189172) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 137999850012710) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 130852890460196) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 15369412773) (lf 131955623329876) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 138005219033168) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 7305739405685070168100) (lf 1941613) (lf 1941613)) (lf 7822194185559232315408))) (node (node (node (lf 13356032135) (lf 6420241643651337650206) (lf 13356032135) (lf 13356032135)) (node (lf 7583686673) (lf 738675560569667598) (lf 7583686673) (lf 7583686673)) (node (lf 65426915254343) (lf 8781623031379431981064) (lf 65426915254343) (lf 65426915254343)) (lf 135805189939383)) (node (node (lf 44531361898509) (lf 100067101294636) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 1098963531296833558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 8707691946493453205524) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 3825393673) (lf 138550545711156) (lf 3825393673) (lf 3825393673)) (node (lf 12819292319) (lf 1130512370469748792) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 118759604551736) (lf 15906676933) (lf 15906676933)) (lf 3309929)) (node (node (lf 127005875364007) (lf 131956428636256) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 1130537662727225452) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 882806687403638840) (lf 15906676909) (lf 15906676909)) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 137997836746760) (lf 11745468587) (lf 11745468587)) (node (lf 129757137682628) (lf 8707538817509052563464) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584211025) (lf 9076843027138708570180) (lf 7584211025) (lf 7584211025))) (node (node (lf 24740957888523) (lf 8264961087021922041886) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638464533) (lf 698140415546802196) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 81373390077966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 210014103650366)) (node (node (lf 14161207443) (lf 138550008840236) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 16846274670) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 127553416003606) (lf 14967038111) (lf 14967038111)) (lf 3359035)) (node (node (lf 10478164998020038606860) (lf 123157516910646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 1130533261996294212) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 135253218738246) (lf 16577847527) (lf 16577847527)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 16845471756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512451469814947858) (lf 8707601867903835865096) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662515) (lf 1062977062656868432) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049477) (lf 9298059819944828796958) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 972862741596012564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374647496) (lf 7969741115451901263886) (lf 119311374647496) (lf 119311374647496)) (lf 3449251)) (node (node (lf 810733704834072708) (lf 8855392014166615818286) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 1130533259848810532) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1098960780235767830) (lf 942181) (lf 942181)) (lf 3227975)) (node (node (lf 999903581552459926) (lf 131954281152576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126458200121478) (lf 1130537660177088582) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257865) (lf 130857453863016) (lf 15638257865) (lf 15638257865)) (lf 8855139796094808195088))) (node (node (node (lf 2617434119) (lf 1277980) (lf 2617434119) (lf 2617434119)) (node (lf 131404458745999) (lf 1130531059214909452) (lf 131404458745999) (lf 131404458745999)) (node (lf 117112149942421) (lf 8560181037701221892104) (lf 117112149942421) (lf 117112149942421)) (lf 139104664461493)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957911) (lf 882790749182656534) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 129752305074196) (lf 1728715) (lf 1728715)) (lf 3490073)) (node (node (lf 100615985488007) (lf 7896107282434980642868) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 1130531060959739942) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149)) (lf 3408225)) (node (node (lf 1324087980348203014) (lf 1753174) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 48933166948361) (lf 1130533263338471512) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429734148749317144620) (lf 8707908128071660404772) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 6715398548333900709904))) (node (node (node (lf 9731907719) (lf 8855211861385427648542) (lf 9731907719) (lf 9731907719)) (node (lf 7583834129) (lf 828747553117241358) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151126) (lf 78074720927756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1112522164304265398)) (node (node (lf 1140957193) (lf 109962706092076) (lf 1140957193) (lf 1140957193)) (node (lf 4362543159) (lf 16845668388) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 891794095449096212) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 5972860937) (lf 9298023804341949300790) (lf 5972860937) (lf 5972860937)) (node (lf 141300197744825) (lf 1130522266074546232) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 135252279214136) (lf 15369543845) (lf 15369543845)) (lf 3244397)) (node (node (lf 15637733541) (lf 698134917183275016) (lf 15637733541) (lf 15637733541)) (node (lf 1044953874296258756) (lf 1130538762373087342) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584210991) (lf 1062950674377605176) (lf 7584210991) (lf 7584210991)) (lf 8855337954478412857360)))) (node (node (node (node (lf 1409359877) (lf 86871887822876) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 1071941932593037320) (lf 15772016811) (lf 15772016811)) (node (lf 129757137633420) (lf 107761266884616) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192107241) (lf 1071965570347958342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652997286160605188) (lf 105563719991326) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 93089501971846011145191444) (lf 738675560972320788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348821) (lf 82472901722126) (lf 53332287348821) (lf 53332287348821)) (lf 141303419248833)) (node (node (lf 3557007381) (lf 100067235512366) (lf 3557007381) (lf 3557007381)) (node (lf 2056371) (lf 16846340214) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 17181098006) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408193)) (node (node (lf 990895282651873428) (lf 8265042170506912530496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 1130537660042870852) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 15838576720) (lf 16577781927) (lf 16577781927)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 7379517370382741323804) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1130494775330652172) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8707610875103090622472) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1071986461069115472) (lf 2007157) (lf 2007157))) (node (node (lf 6346382602072256233604) (lf 1294366) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 1130533258775068692) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 1062927584633421838) (lf 761939) (lf 761939)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 123156980039726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559221) (lf 1107975678689460260) (lf 12953559221) (lf 12953559221)) (node (lf 1594336947366314084) (lf 91270471270436) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3178833)) (node (node (lf 1315079681447600132) (lf 131954818023496) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259987013) (lf 138003205521488) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 130857722298476) (lf 16175145161) (lf 16175145161)) (lf 6420178585559972954128))) (node (node (node (lf 10134560903) (lf 9298113862040845713436) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 1130537656284774412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 972852292208951304) (lf 134704738771093) (lf 134704738771093)) (lf 1135041812513980596)) (node (node (lf 711647915559436422) (lf 8264925065921484406828) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669463) (lf 85222218137622) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 7231862348601457147924) (lf 1663131) (lf 1663131)) (lf 3490077)) (node (node (lf 819742003734659206) (lf 117659824472116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516151) (lf 1098969578946330662) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 127554489745446) (lf 7852564549) (lf 7852564549)) (lf 3539297)) (node (node (lf 10847144912193109417990) (lf 2064508) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 1130538760896692312) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 891803991053746214) (lf 15906726061) (lf 15906726061)) (lf 7895990169053459496976))) (node (node (node (lf 110510650499205) (lf 7895990176750040891422) (lf 110510650499205) (lf 110510650499205)) (node (lf 1369155863667114000) (lf 1130512367651176462) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 122610110881943) (lf 101164465455116) (lf 122610110881943) (lf 122610110881943)) (lf 2056435)) (node (node (lf 79724190736521) (lf 131952938975276) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 16845832248) (lf 12953526455) (lf 12953526455)) (node (lf 2072797) (lf 1098959680724140052) (lf 2072797) (lf 2072797)) (lf 3260711)) (node (node (lf 1261056277933637640) (lf 8855337975369133785142) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 140750441922748) (lf 1130534360702631992) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 118760409858116) (lf 7047274567) (lf 7047274567)) (lf 3244399)) (node (node (lf 12416491657) (lf 10402988040) (lf 12416491657) (lf 12416491657)) (node (lf 1044953874296258696) (lf 8707493781512778776584) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131957436268774) (lf 891820483728162884) (lf 131957436268774) (lf 131957436268774)) (lf 1179664))))) (node (node (node (node (node (lf 90119) (lf 8855446040869469945872) (lf 90119) (lf 90119)) (node (lf 127555698213028) (lf 1130494775062216712) (lf 127555698213028) (lf 127555698213028)) (node (lf 15906463941) (lf 666607517010395144) (lf 15906463941) (lf 15906463941)) (node (lf 131407344877742) (lf 1044942872669454404) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9597722763) (lf 8855247890182446678046) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1130531059349127182) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 135249326424076) (lf 135804116164759) (lf 135804116164759)) (lf 141304224719085)) (node (node (lf 9731948680) (lf 9298113870836938735660) (lf 9731948680) (lf 9731948680)) (node (lf 1564861) (lf 1269840) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 90170020102166) (lf 794719) (lf 794719)) (lf 3244337)) (node (node (lf 1302683) (lf 1490998) (lf 1302683) (lf 1302683)) (node (lf 1459212463588810756) (lf 1130512371275055172) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7986798663) (lf 135253084520516) (lf 7986798663) (lf 7986798663)) (lf 3162487))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 7315234853) (lf 1130538755527983112) (lf 7315234853) (lf 7315234853)) (node (lf 1513271053890756680) (lf 129751499767816) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507124990184) (lf 8781623065464292442182) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988683) (lf 9298023791147809767454) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447573) (lf 1130504671472320532) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385289) (lf 118756785979406) (lf 5973385289) (lf 5973385289)) (lf 141303352131776)) (node (node (lf 99516339626131) (lf 8855301942174068244526) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 1130504672546062372) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 828744800177422358) (lf 123709958095064) (lf 123709958095064)) (lf 3178821)) (node (node (lf 10551960965571011592206) (lf 1572928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 127008023060679) (lf 972886381565771846) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800420) (lf 127557845188696) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408255))) (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 891797947766325260) (lf 7449468943) (lf 7449468943)) (node (lf 48933972254741) (lf 882780299124572168) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781667380) (lf 8781713156148537688168) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 81604190059559036492267526) (lf 9298113863140357341214) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633258007) (lf 10403102742) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 91269397528596) (lf 1810635) (lf 1810635)) (lf 3195149)) (node (node (lf 5838725143) (lf 100067638165556) (lf 5838725143) (lf 5838725143)) (node (lf 12685058205) (lf 891803996086911014) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 118758262374436) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 12148121765) (lf 123158724870216) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745223) (lf 138004682096720) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 135256305746036) (lf 15906726059) (lf 15906726059)) (lf 7084324422609508073488))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (node (lf 7583686701) (lf 1130485979371716622) (lf 7583686701) (lf 7583686701)) (node (lf 9003002018649834406036) (lf 1107960283043332104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 1187857) (lf 98967589650476) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1130533258909286422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 747678907372978196) (lf 6510321693) (lf 6510321693)) (lf 3490079)) (node (node (lf 1543675913) (lf 9298122882434240004148) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 882806692436803640) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 107764488110136) (lf 15638241477) (lf 15638241477)) (lf 3178857)) (node (node (lf 15503646887) (lf 123159664394326) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906183) (lf 1108013062084804712) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175177901) (lf 1107976775717748774) (lf 16175177901) (lf 16175177901)) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 6715326497336932417564) (lf 1204357) (lf 1204357)) (node (lf 127555698196616) (lf 891797947497889800) (lf 127555698196616) (lf 127555698196616)) (node (lf 14832672909) (lf 7305586267904576503816) (lf 14832672909) (lf 14832672909)) (node (lf 7584211053) (lf 1107993268392165444) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624270987) (lf 7379517371482252951582) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 1098963530759962638) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 1098955282677628940) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513899808129212)) (node (node (lf 12013707411) (lf 123156845821996) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 16846225512) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 108861718052886) (lf 778271) (lf 778271)) (lf 3408183)) (node (node (lf 51129237020685) (lf 8855401025763917086774) (lf 51129237020685) (lf 51129237020685)) (node (lf 14295834821) (lf 1130522266879852612) (lf 14295834821) (lf 14295834821)) (node (lf 16577798375) (lf 127556637229126) (lf 16577798375) (lf 16577798375)) (lf 3342711))) (node (node (node (lf 9463472261) (lf 6715425576528734748700) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1130484879725854732) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078722576) (lf 17180983304) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986913395) (lf 1071975465952673872) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293082253) (lf 8265042151815214858270) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322458773) (lf 1130512368053829652) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 17181032462) (lf 123709622509769) (lf 123709622509769)) (lf 3219847)) (node (node (lf 117108525670533) (lf 131953073193006) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389140541) (lf 1130522264732368932) (lf 8389140541) (lf 8389140541)) (node (lf 140752589652184) (lf 8707754997987748134934) (lf 140752589652184) (lf 140752589652184)) (lf 3342661)) (node (node (lf 122606218043535) (lf 9298113881832055013440) (lf 122606218043535) (lf 122606218043535)) (node (lf 117661167575174) (lf 1130533262130511942) (lf 117661167575174) (lf 117661167575174)) (node (lf 1621357445551784008) (lf 135254426697816) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 7379400270195359711248))) (node (node (node (lf 1543626759) (lf 9298059818845317169180) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 972862741059141644) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400518164) (lf 9002893888271801679880) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664576181)) (node (node (lf 96216999387275) (lf 9298122870339612098590) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104703966975552176150) (lf 747682760361295894) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 9932767252) (lf 1827019) (lf 1827019)) (lf 3375385)) (node (node (lf 100615985488019) (lf 105565196386356) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 972868789379727398) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 134151425392676) (lf 7315726437) (lf 7315726437)) (lf 3391835)) (node (node (lf 125906229502117) (lf 1736788) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 17181925456) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 8560118002699601379364) (lf 68726792478765) (lf 68726792478765)) (lf 8264916043329066860560))) (node (node (node (lf 1122313) (lf 7084324430306089467934) (lf 1122313) (lf 1122313)) (node (lf 4362444817) (lf 1130493675953225742) (lf 4362444817) (lf 4362444817)) (node (lf 48934106488855) (lf 8707908112678497615880) (lf 48934106488855) (lf 48934106488855)) (lf 135805928259798)) (node (node (lf 1140973577) (lf 8855301941074556616748) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 1130537656955863062) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 882786896194338836) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 5972877321) (lf 7822284278442500816950) (lf 5972877321) (lf 5972877321)) (node (lf 12819226783) (lf 101165472284728) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 127555697705016) (lf 15906676901) (lf 15906676901)) (lf 3342697)) (node (node (lf 1035927981531652230) (lf 9298240000213807661152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 1099009161364930670) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980484269) (lf 891813886658396216) (lf 16980484269) (lf 16980484269)) (lf 109960827043856)))) (node (node (node (node (lf 80273610948740) (lf 7822131141761518780444) (lf 80273610948740) (lf 80273610948740)) (node (lf 11611234443) (lf 1044920334828765192) (lf 11611234443) (lf 11611234443)) (node (lf 120959836651660) (lf 90169080578056) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584194665) (lf 972886377069412422) (lf 7584194665) (lf 7584194665))) (node (node (lf 24740957921293) (lf 8855256897381701435422) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 1130485979774369812) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 7231790287708884205582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224686305)) (node (node (lf 7748434236364146507923) (lf 98967723868206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 16846323828) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 129752439291926) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 85837127663780156267462668) (lf 131953610063926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 1071964473856475204) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 17181491270) (lf 16040911047) (lf 16040911047)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 738675560435449868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430150867) (lf 7305658325498614562824) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 1071984262045827152) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 116558836432926) (lf 10537246853) (lf 10537246853)) (node (lf 9002839869819446395028) (lf 1130522263658627092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687688) (lf 882783597659455502) (lf 123159866687688) (lf 123159866687688)) (lf 3514795)) (node (node (lf 954848892909928580) (lf 9298113871936450363438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094009373) (lf 1071946881670430756) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 1107967979624726550) (lf 876647) (lf 876647)) (lf 3293511)) (node (node (lf 999903581552459918) (lf 138551351017536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 1107994370387132486) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 134155988795496) (lf 132506789388489) (lf 132506789388489)) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 138548935098396) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 1071941932861472780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237781) (lf 8707754990291166740488) (lf 121510599237781) (lf 121510599237781)) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 7084333445201925619756) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091735) (lf 1130511268676403222) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 134150351650836) (lf 2056403) (lf 2056403)) (lf 3375389)) (node (node (lf 118208171532423) (lf 8265042163909842763828) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 1130533259983028262) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 108862791794726) (lf 7852630117) (lf 7852630117)) (lf 3440993)) (node (node (lf 1324114369164197927) (lf 1835104) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729259970569) (lf 1071975468972752984) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 9003056033251550101540) (lf 16175177963) (lf 16175177963)) (lf 7084333429808762830864))) (node (node (node (lf 110510650499207) (lf 94568603549726) (lf 110510650499207) (lf 110510650499207)) (node (lf 1369155863667130412) (lf 882790748645785614) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 119311441748167) (lf 81373255860236) (lf 119311441748167) (lf 119311441748167)) (lf 135805122822326)) (node (node (lf 44531361882121) (lf 7822320301741961707564) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543157) (lf 11141341222) (lf 4362543157) (lf 4362543157)) (node (lf 1810645) (lf 8707754996888236507156) (lf 1810645) (lf 1810645)) (lf 3162407)) (node (node (lf 5973155861) (lf 109963377180726) (lf 5973155861) (lf 5973155861)) (node (lf 141300197728441) (lf 1130531062167699512) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 17181376568) (lf 1892455) (lf 1892455)) (lf 3309933)) (node (node (lf 12416508041) (lf 1130480481410842632) (lf 12416508041) (lf 12416508041)) (node (lf 972888033719779464) (lf 140754334629998) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503521126143666995246) (lf 1071957873766563896) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 9297870667660967264284) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981860438154) (lf 1130534357481406472) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62128917192777) (lf 108860778528776) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 1098987168514834502) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86321394720907) (lf 7822284265248361283614) (lf 86321394720907) (lf 86321394720907)) (node (lf 93091568025198314593337364) (lf 1130493676355878932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 90169483231246) (lf 5973401685) (lf 5973401685)) (lf 141304157569248)) (node (node (lf 5704491029) (lf 7896026214343152943150) (lf 5704491029) (lf 5704491029)) (node (lf 1400987) (lf 2097307) (lf 1400987) (lf 1400987)) (node (lf 1585320401323098192) (lf 7305649325995941199894) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440961)) (node (node (lf 990895282651873420) (lf 109964048269376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1468229559387750471) (lf 1107993270875504708) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15503777959) (lf 15972810832) (lf 15503777959) (lf 15503777959)) (lf 3506557))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 828747552983023628) (lf 3154468903) (lf 3154468903)) (node (lf 16309182611) (lf 7305739390291907379208) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415253) (lf 1099008059235991632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 1071941933398343700) (lf 31339772796967) (lf 31339772796967)) (node (lf 778323) (lf 8781623034677966864398) (lf 778323) (lf 778323)) (lf 3227913)) (node (node (lf 954862087519248516) (lf 131953073193006) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559213) (lf 1130538757407031332) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 101166076067876) (lf 1892581) (lf 1892581)) (lf 3211601)) (node (node (lf 1315106070263595045) (lf 1638472) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 40136939708425) (lf 127553751547984) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 135255768875116) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 7379409277394614468624))) (node (node (node (lf 11208302727) (lf 8855401011470265925660) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1107970729880502284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 1044909887320621064) (lf 121510330671253) (lf 121510330671253)) (lf 1135041812513849524)) (node (node (lf 783705509597364358) (lf 8855220876281263800364) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505322647) (lf 972862741730230294) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956932425629850) (lf 7305649324896429572116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845)) (node (node (lf 963857191810515078) (lf 131953475846196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 1130537658029604902) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 129753513033766) (lf 7852564517) (lf 7852564517)) (lf 3195235)) (node (node (lf 12282355879) (lf 117661971955796) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745161) (lf 1130533264412213352) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175177957) (lf 972868784883367974) (lf 16175177957) (lf 16175177957)) (lf 8264925050528321617936))) (node (node (node (lf 13490004101) (lf 95668115193886) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 85221681266702) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 107761535320076) (lf 135804250415303) (lf 135804250415303)) (lf 2056427)) (node (node (lf 79724123619464) (lf 1409068) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 13154607172) (lf 12953526453) (lf 12953526453)) (node (lf 1810589) (lf 1107966880113098772) (lf 1810589) (lf 1810589)) (lf 3309863)) (node (node (lf 1261056277933621256) (lf 109963377180726) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 140750441922744) (lf 1130537659237564472) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 127556503011396) (lf 7047274535) (lf 7047274535)) (lf 3285391)) (node (node (lf 15637880997) (lf 16845438984) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874296242312) (lf 78074452492296) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080995317913796782) (lf 8707755023276515573828) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 138548129792016))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123154966773776) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127554490237064) (lf 828747552714588168) (lf 127554490237064) (lf 127554490237064)) (node (lf 13624713357) (lf 8781316786604770230280) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 1062957271447371844) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 98966650126366) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 1130533258372415502) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 17181016076) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345131228)) (node (node (lf 9731932296) (lf 8855401020266358947884) (lf 9731932296) (lf 9731932296)) (node (lf 1548467) (lf 2056272) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 91269531746326) (lf 6510338079) (lf 6510338079)) (lf 3277107)) (node (node (lf 1269907) (lf 138550679928886) (lf 1269907) (lf 1269907)) (node (lf 1459221259681832964) (lf 107762542051396) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7986798631) (lf 17181474884) (lf 7986798631) (lf 7986798631)) (lf 3211639))) (node (node (node (lf 2483200005) (lf 9297933718055750565916) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 140747891343368) (lf 7315234829) (lf 7315234829)) (node (lf 1513262256791027728) (lf 130851011411976) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140753663541484) (lf 9076843028238220197958) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973625493) (lf 882790749048438804) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 130851414065166) (lf 6510288969) (lf 6510288969)) (lf 1157563658807279808)) (node (node (lf 117108525670547) (lf 105564793733166) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575925) (lf 882795697320525860) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 882787995705966614) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195205)) (node (node (lf 10551960982613777399830) (lf 138551351017536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118210990497927) (lf 1130522267014070342) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 129756868477016) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3441023))) (node (node (node (lf 1543577607) (lf 9298023790048298139676) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 1130512367516958732) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 7969876220142187741192) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 9003074085033454960744) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9961448974183116652550) (lf 8265105202209998159902) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633159703) (lf 16845553686) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 101165002326036) (lf 2056413) (lf 2056413)) (lf 3244301)) (node (node (lf 5838921751) (lf 9297978767246163886132) (lf 5838921751) (lf 5838921751)) (node (lf 16980091061) (lf 1130512369261789222) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 127554355527716) (lf 1990891) (lf 1990891)) (lf 3424597)) (node (node (lf 11611185285) (lf 131954818023496) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 138005084799056) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 17181868148) (lf 16040943787) (lf 16040943787)) (lf 7379472327789397770256))) (node (node (node (lf 11208417415) (lf 9298239962830412316700) (lf 11208417415) (lf 11208417415)) (node (lf 4362461201) (lf 10403037198) (lf 4362461201) (lf 4362461201)) (node (lf 9003002017000365523092) (lf 8560262102494514708488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986667575)) (node (node (lf 9346855575561) (lf 7084369473998944649260) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 1071941933532561430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 8707610881700160389140) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 3825393685) (lf 123157382692916) (lf 3825393685) (lf 3825393685)) (node (lf 12953575583) (lf 1130511270958104632) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 108863999754296) (lf 15638241445) (lf 15638241445)) (lf 3211625)) (node (node (lf 15503515783) (lf 131955757547606) (lf 15503515783) (lf 15503515783)) (node (lf 119310502125705) (lf 1130538761970434152) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484325) (lf 8781623047872106397734) (lf 16980484325) (lf 16980484325)) (lf 100065222246416)))) (node (node (node (node (lf 1138823) (lf 7084261378811794538524) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1130512367248523272) (lf 1400875) (lf 1400875)) (node (lf 15906414733) (lf 675614716265152520) (lf 15906414733) (lf 15906414733)) (node (lf 62129856913489) (lf 8560262135479863541828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 100066161770526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 1107970730014720014) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8191327264458147414166) (lf 8707908114877520871436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9335178535360133824700)) (node (node (lf 14161191059) (lf 131952938975276) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 15838961772) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 10066984982) (lf 15101321431) (lf 15101321431)) (lf 3424567)) (node (node (lf 10478020865789331144716) (lf 117659958689846) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369576645) (lf 1044942876092203076) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 129755660517446) (lf 15638257863) (lf 15638257863)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 7084360458003596869660) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 698140415009931276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078722576) (lf 7305649318299359805448) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577896691) (lf 1098997064119550032) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279629) (lf 8855337962174994251806) (lf 10537279629) (lf 10537279629)) (node (lf 6936804533563976614036) (lf 85222083919892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622493385) (lf 6789140487533087719438) (lf 123709622493385) (lf 123709622493385)) (lf 3350935)) (node (node (lf 117110136348821) (lf 1425454) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 1044925283906158628) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 972859988790345750) (lf 843877) (lf 843877)) (lf 3162439)) (node (node (lf 855771350710796430) (lf 117660629778496) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 126457260597382) (lf 1071965573368102982) (lf 126457260597382) (lf 126457260597382)) (node (lf 132506789404873) (lf 17181638744) (lf 132506789404873) (lf 132506789404873)) (lf 85771570872336))) (node (node (node (lf 2617368583) (lf 116558702215196) (lf 2617368583) (lf 2617368583)) (node (lf 105015105872015) (lf 1130522263121756172) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530437) (lf 891787498379329544) (lf 119311307530437) (lf 119311307530437)) (lf 134706483601589)) (node (node (lf 87420906365063) (lf 131951999451166) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 1130494776001740822) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 118757188632596) (lf 2056415) (lf 2056415)) (lf 3408153)) (node (node (lf 118208171532435) (lf 109963242962996) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 1130522264866586662) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 135250937036836) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 1026919682631049348) (lf 138552693194836) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120437257) (lf 1044953871208480856) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 7969885242734605287460) (lf 68727060930605) (lf 68727060930605)) (lf 8855211853688846254096))) (node (node (node (lf 4899086345) (lf 7379472335485979164702) (lf 4899086345) (lf 4899086345)) (node (lf 7583834157) (lf 747682759824424974) (lf 7583834157) (lf 7583834157)) (node (lf 65426915254295) (lf 8781713103371979554824) (lf 65426915254295) (lf 65426915254295)) (lf 135805928259766)) (node (node (lf 44531361898505) (lf 105564659515436) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 1130538756467507222) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843421) (lf 8707745989688981749780) (lf 1843421) (lf 1843421)) (lf 3260709)) (node (node (lf 5973155863) (lf 7896071254737473241142) (lf 5973155863) (lf 5973155863)) (node (lf 1581121) (lf 138001057972280) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 129754720993336) (lf 16443547845) (lf 16443547845)) (lf 3178861)) (node (node (lf 12416508069) (lf 138553498501216) (lf 12416508069) (lf 12416508069)) (node (lf 128106595131529) (lf 1130537662861443182) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167084) (lf 7969885253729721565240) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 7896107262643771342864)))) (node (node (node (node (lf 1089541) (lf 7895918118056491204636) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 1130531058946473992) (lf 15772000427) (lf 15772000427)) (node (lf 129755929673868) (lf 91268592222216) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584194641) (lf 1044943972181082182) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887652990688889487364) (lf 100066161770526) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864341) (lf 10403086356) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 7305577264003856629774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224686273)) (node (node (lf 1220629) (lf 7084369475098456277038) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 16509747227) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 130851950936086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 138550679928886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295801989) (lf 1130534361507938372) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 14496235600) (lf 16040911015) (lf 16040911015)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 9297969746852769595420) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1130493675819008012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 747672310303211528) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 1099005860212703312) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988677) (lf 117658348077086) (lf 11610988677) (lf 11610988677)) (node (lf 9002857884217955877012) (lf 1044920335634071572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866671304) (lf 1153029266276384782) (lf 123159866671304) (lf 123159866671304)) (lf 3547567)) (node (node (lf 954862087519248530) (lf 117659421818926) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107757) (lf 1130534359360454692) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 8707908120375079010326) (lf 942183) (lf 942183)) (lf 3342663)) (node (node (lf 8191210140077751713934) (lf 117661166649416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 1130538759688732742) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145189) (lf 135255500439656) (lf 16175145189) (lf 16175145189)) (lf 9297861653864642740240))) (node (node (node (lf 4765048839) (lf 8855392004271011168284) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 1130534357749841932) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 8781541966586139164680) (lf 134704738771141) (lf 134704738771141)) (lf 134705544077493)) (node (node (lf 96217938911367) (lf 7379481350381815316524) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 891797948437413910) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 135249863294996) (lf 1728667) (lf 1728667)) (lf 3391773)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (node (lf 532543) (lf 1071947981182058534) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 11140726822) (lf 7315693637) (lf 7315693637)) (lf 3490145)) (node (node (lf 1324114368627269638) (lf 1966192) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333810761) (lf 1130534362850115672) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484331) (lf 828753596270444582) (lf 16980484331) (lf 16980484331)) (lf 7379481334988652527632))) (node (node (node (lf 13490004103) (lf 9297933719155262193694) (lf 13490004103) (lf 13490004103)) (node (lf 1369155862459154448) (lf 1130511268139532302) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 119311441748119) (lf 82472767504396) (lf 119311441748119) (lf 119311441748119)) (lf 1112522164304265398)) (node (node (lf 5435957261) (lf 8855337969871575646252) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719541) (lf 16845684774) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353237) (lf 9002902902068126203924) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 5973155849) (lf 7896107283534492270646) (lf 5973155849) (lf 5973155849)) (node (lf 106115624304824) (lf 1130533261190987832) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 108864805060676) (lf 7449944167) (lf 7449944167)) (lf 3162479)) (node (node (lf 15637880999) (lf 698136016694919176) (lf 15637880999) (lf 15637880999)) (node (lf 1044945627757707400) (lf 1130538762775740532) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192090799) (lf 1098979471933440056) (lf 132507192090799) (lf 132507192090799)) (lf 116557896908816)))) (node (node (node (node (lf 4630585349) (lf 7084324429206577840156) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1098963530357309448) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 9127460872) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 1107994367903793222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95117487743115) (lf 7896071241543333707806) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593222676) (lf 747682760227078164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288983) (lf 91268994875406) (lf 6510288983) (lf 6510288983)) (lf 141304157569216)) (node (node (lf 5704425477) (lf 8264961095818015064110) (lf 5704425477) (lf 5704425477)) (node (lf 2056363) (lf 2097403) (lf 2056363) (lf 2056363)) (node (lf 141302345490649) (lf 8560027923010472411158) (lf 141302345490649) (lf 141302345490649)) (lf 3506497)) (node (node (lf 8117414155484147122316) (lf 116561118134336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1468229558448218118) (lf 1130538759554515012) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 9076870068535266164902) (lf 16375513168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 7896026204447548293148) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 1130504670935449612) (lf 4228243495) (lf 4228243495)) (node (lf 1089988771796639890) (lf 828737103596027912) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329415221) (lf 1108016358136594512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 17043571204107) (lf 7896161313535881281566) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772698647) (lf 1130534358286712852) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955020955674) (lf 82473304375316) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3293449)) (node (node (lf 1237015) (lf 7379517383576880857140) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1130504672680280102) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 107763145932836) (lf 1925349) (lf 1925349)) (lf 3244369)) (node (node (lf 1315106069726666756) (lf 138551887888456) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 48933703852103) (lf 138004279394384) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 17181802604) (lf 1925227) (lf 1925227)) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1130538755796418572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 1062924286098538504) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 783713206245908618) (lf 95669054717996) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968320663) (lf 1130522263792844822) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 8707601874500905631764) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 963870386419851410) (lf 1474612) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516143) (lf 1107976778201088038) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 130853024677926) (lf 6778560549) (lf 6778560549)) (lf 3228003)) (node (node (lf 11745419399) (lf 9298122900026426048596) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125765) (lf 1071984265065775208) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 1062940778772955174) (lf 132507057823917) (lf 132507057823917)) (lf 8855220860888101011472))) (node (node (node (lf 13490069641) (lf 7084360459103108497438) (lf 13490069641) (lf 13490069641)) (node (lf 3691421747) (lf 137998239399950) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 108861046964236) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 79724123619464) (lf 138550008840236) (lf 79724123619464) (lf 79724123619464)) (node (lf 105565532897460) (lf 16845930564) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353181) (lf 8707836061681529323540) (lf 16980353181) (lf 16980353181)) (lf 3326247)) (node (node (lf 237595) (lf 116560447045686) (lf 237595) (lf 237595)) (node (lf 140750441906360) (lf 1130538758749208632) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 129755526299716) (lf 7986864231) (lf 7986864231)) (lf 3195253)) (node (node (lf 15637717129) (lf 738675560167014408) (lf 15637717129) (lf 15637717129)) (node (lf 181426532737034) (lf 6124958618387998687240) (lf 181426532737034) (lf 181426532737034)) (node (lf 1080995317913796782) (lf 9002902928456405270596) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 8855391997673941401616))))))
set_option maxRecDepth 524288 in
private def p27250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103420384dc9fa715947e94fd980963ee27bdc61b1ef51e3638b878c9faf1e4c3ae853a8f2f1a143cb86588f0b1e443c24fd580923d3e2c38f4e9fa70f842de4fd1803e0e227e7c61b0b1617fa7e6c61b1dad3f2e36b86e09e6f086c19147279e6e1c9a7e4c587058e07627e3c58f07ca0eba7e1c03d1f853f162c481d89f870fac1cc4fc188b21aca7dfc24103ad3ef611d80e29f7700d43594fb98b0a11ac1d0476d8eda1bfa7dbc0090ade115c1cc4fb588b204d27d9c74f0df93ec626684129f5f164c33b8fad8a8e181223bc47b08ee13727d5c5a91f533c643b24fa78486075a7d2c5ef0a8e196224ac55b08860e22249c4930996125276ac06b1da93e8e21a84909f4318bc2b78548888b11141c44f9f8ade115c78f4f91858e3e423b6c7170eda1692644c01d003232227cec58508e20e8235fc74f0d7d0ba62cc805f07610b9e173830f05d13e6e16081d91e6616aa7ccc6f90d971e243654f9788fe0ec27cac00d0012056a7c9c00902b93e462be805303b10ae603283ae856b0ae418382b49f1f13b47c6c50f0a493e2e23e83aa82c7058c66381731ad5058e0b88177199d057e0b1801102bd371e6e38d51053233627c4c10b02653e1e32188588cc713b425785248cbb198c2a0865c9cdb004c0518e6c9f0b13c434a85289f071a7c2954f818af616a27bfc573039d3df622984dc9ef7170c2fe4f79810a02ea7bbc62f0ade196a7bac6050c493dce1b5836d03d93dc61b482e09edf042c0ae4f6d8a7a14fc2fe4f6b8e2e1db27b4c023045206fa7b3c62f1d2d3d9608581389ec704bc1594f61810a037233ac6790d4119c633885450ce939f60c28e7d09b93d760938f5c9ebf166c0f6452d86120c441bd452b8a5a1304295471586061c8c38a42cb85961e9e3d3870f8f1e1c3a7aec4f903353d6e337866d05be123a7acc2db091d06760c1819c9eaf14442924639886e18e23bfc7930efd3d5604280da9ea7085400a4f2d80963cb27a8ce5302653d3e16081d89e9b0d941bb4f4b8b120e7a7a4c05707413d1e37787818efa1e027a2c28306453d0e01e81349e83165c2a44f3f8c021ae279ec1fb045d3cee2278f1e9e7301c4375c6eb1e6f1e4c35d47698ed21c163c487049e6b169c0eb8f338c021d923a0c74f0e813cc63c887009e5f3c6439d4f2d873e3cae0388f298e5e1e4435c4f278022004c06d4f2587b60f045074f2384260952790cb7d05262b023a3c78f0e8d3c7e1f68f1d80660e6278dc5490cf618d426e41c39d66070a3cbc4af0d4d1ac63cb86b10ea6145a78cc7910e5d3c5e26484db08293c5602d80809e2709542ff4f118b1616f2318c67b0c613c3e2a883cd070d3c3636386ec8c6318c426e4f0b8526154c01381c09e1315441e885a89e0f3c1c07b80e919453c1e63980f119013c1632a868a8d67042c09a46ad89ea0e3420a465183020d640a181a68c97194432585488d1b1d5c3ac871e836706140d9437f88e61acc371413d89f61a3209bc137001a04f21bec37f060a0df2355c0070d5a1aaa77ec0691df93c0e28c8f018d263bfe3d087508da31e3c3684efd89163b2277dc6110aee16aa77cc553037d3bde27a84189deb0a0c1714ef3807a04e2778c01302b93bbe3c887649ddb042c0b04eeb807e0052774c43509b93b9e1f08edc9dcb084c11747778f221dda771ca8b15121372395c74f0e553b863c986ea8ce718bc3394edf85220bfa76ec58f075d3b6e08683229da3042c379c03b055a04e2357c6af0de5023e0c4808e8dcf16542ce82568d6f1b9c28c86b70eb51b7e76886de9db317c412d4ed78b8617ea76ac59d075d3b4e085815a9da31e8c3a84ecf825a049c00a4ecd8a8e196a765c4f508c53b262cc83b28e971d2c28c4ec78b3a0eca75bc1831d6d3b1619f837a9d8710d423346c78f121b1a760c34106f53ad60c18eb48ee71e243b94ebf89de105275ec6790d193aee3c987269d731b5c3a9474b9cba1d4a3a4c7590e951ace35987489d53060c7544eb789fa3ad619f819c9d671cac3a786f09d630cf47454e4b89fa392a757c70b0f1e1b62754c4ff1d513ab639387930ecd3aae0c2818901b53aa61a6819c9d4f170c2f74ea58426095a751c58d0b793a862b1865b0a8a16f274fc5450a8e17ea74ec53d0a7e17ea74dc6b50f393a6604885cb1d153a5e2c9866e9d2b0d844464e79866a39e2749c7a10f293a4619e83769d1f0bac18b825e9d1b02d40ce4e8b842608d2738c6f50f221c923f9ce710fe609b447b4e8988061372743c30904ad3a1633c834b0bda1a3a741ce6f06e13a0638d86d78f321b5a73fc1c5068608ba0dac0d7036939f608981b28e131e643844e7b822e18ec2324e7989d6173c3414e77850639d61098343064539ce0bf84eb032139c613782730f8d39be72e871a9cdb06740cc8345027139ae27586809cd3158c2de4e678ade0e62301c6e90c031e4437a40e18c02150c30140df81be003c07047218d6e1c82732c97d05de255a731c10b002939860c281b49cbf10d42324e5d8f321e5a72dc7191cb31e8c36f4e578f521b963ac86e48f431e8c3d04e55812208d2729c2fd1ca30cec1bb4e4f868608c2726c7a10f461c62725c18301720d240ce46db8a0e22ea35ac6b50db5066e0c1819a9c9305fc272832b032114760c0850706aa069a28dc401082512e628e84b90a35) (q (ReplayFast.packedGroup 6 0xfa46a04ff389fa420a4c0cd4f1fe6353245bc8b702862602343c4f10d0d422e36b8e48a1130c240ce50878a9e168a811c053204541ee1558460a0af16541d94cafa032186465745ada032186430085aca06f15442d449b789de104a4bac2bb02c11d6664e905703f2350c3ac903720ae25d44db4d1f8252045268ec0251e1d26de02e87931a3a014468f49778ab60e22455c9b71156050c4bb49b7828e05144464975936e051c0a2897520f6229a839c4590731415e82c903720ad414618282eaa06f350c3ac905920a240dc682820120e61c4c69e8167198542162668528a1070cfc0cd508186ce06ba68fcd1f20ff15ec30c839f20fb3ea42d5507b86d606ba83cc285022941de30f85bca0eb16347fe5037a0b240da839cd41076e34fa838c46309a61052837c4cd0a4941b638387288b5b1d942d5c5ad0a5e16aa835c51103611aae084802101061aaa733c45f1ccd416602f83ac8f23017c3c85037a06e350a828cd4320b2017c82850698806023a833cb2916561372747c3691d1d418618b82ea8eb3016c3ac800d02c205741b58033005a3984260905f899a1052799cead1a9532be7998d4a8eb31d6465782011a7932be6a1875920be32ba6e6cd4b0aa200a43b38dcb9d760e22657c05b075a0204072906103ea32bc6e68dcb00a218642bd9065873e1ccc831c707085141861d69056a0bf016c82cd0591a8541762a785a4a0b715ec1cf5019809e40627cec57d03ad1d063a0876a9a9715442d349b98b2a0ec23ccc57b0c320e7c797842c8eb3016c6a183ad0f323e7404081f905da350c64e8d41020634ec02882410b1226e40eb83b70df234fc3bd8f9f0e26103c15a8d4d1986352414b86170eb225746a5861f1aa13e766a1879900b60eb481b89b983f2415a3ccc05b075a416c4dc808101ca1e624dcd05b00b635144db8175093e330c7ce89b8a0b7016c82cc3ad20a1415e64e8d411a7640a602890289d1b3a347a550558a9e16b23cccc9d1a8e3504028857b0c321e62829c6190c2e374a828cd470782350281bcd45077e3502818c09d002940a67a5858904823a32807ce9d1e21402674f9038a0031a6c1be4ff98f4a397473c4f9d82163dbc0b08f9b86d63e662888e609eb7162c76b4f05818e3e640eb4e8d8e6e1bfc0eb4799873e1ccc383842d0a2a12d23cbc2bb02bd1e4e2ce83b08f23163c1d8478f8ad21e5a3c5c59b1eb51e262be8f9a8efb15f481b47618a9a40223afc57d20611d662c090008eaf0f14807474f808a40623a6c0571f391d0e02b8ff8832319e4782417f82fe06420d1c181034506a60c081a88e7f13f4746419382fe064a0cac17f0329063e0bf818e834f06040d341a5830206920dac36d03691c8e1e890288dbb1c8c36e47178eb21d5a369c7590da51b0638b86c08e6b1d3c39a470b8f1e1c2a25fc799097d10ce3be843285031df414047398efa1e2a1ffc78907fd1c1e3c4873e8d8b1e4c36240078f22001a29dc7610a751aa63af853a897f1d3425f44338e8610ca1ffc73907fd0a063838280800f1aa40034fa58d0a15a47d24fef83063fba827c59507553fee0288ffaa09b13cc7ab4f8f89523e3a7e2c0571f893f661e38fd88c7319ec31c4f698ab23da27a5c0571e9504f633c813c9d230d947484115830e04520cbc183032d06660c18198833f060c0cf45c98cfa1722345c6790d151a2633c86888d0f19e434341b1830a06c20dbc185036d06be0c281ae8d1f19e43474e6b867239aa3bcc5990ef13a1627d8e84a0970c5c18882e29f5707740af439d8af63eac1ce5049886a1232823c6070bf541160658014a0670f44819502f8a6217d211cc57d205e0762119c233061208e2821c3e3075d40a60149028a083004c05d503f80be3bbe2ca83ae85d30f9c23e82e88deb15ec37a8eef1f0139de1b48e76a07b165c30e85fa8e5f0a4409c46ff8e2e1bfa37ac6f50e5e07641d082bb08d2058281dc10b0d66005405784fd0806106281cc5930cd940de12186111e6940d600980dca06700a47848ead205140c67a7902f9e6616a2816cfa90b4d39b627e8e6c9f1716647c5502b8ea61d163cc8744a053154422246738b360b643394f7d80d63b1a22ec45d1ef9409e12481d6a04b153c2d450238afa3fa2810c0e700e1407e03382df1ebd407601e8014a03711b41d050198afa3efa80bc08909b9405603283b2a02715442bb86110b4d40460798070a01f153c7c0500d9d5a3e027b5c6c11ed6169a805cf6b0d81402630a85a68ec71bfc29d87170ec53e5e0348f9688a3114426e477980d2122c1d8475d8bea14ec3bc87930eb9401e27a8464a00b163c801c05f075d3c0e2828f02a003170430685f48ee31e4c3b846c98f221b223bdc7890ef53f0e79882768e27159438947a3843209523c1c6ff0c8e1c5c3c1471388b23f0a181c7a30e260c0a7e9c58f1fa53ffe05c81349ffb18bc3364ffb8b020e7a7fcc2bf1f893fde01780809feb163c1f483ae8f1b19a43c686fe9f73015c7dc4ff38b1a19ca7f8c0c70d961cca7f7c4f903313fb60eb82791e633cc437a4feb86c60b8418383769fd30afc0ec4fe785b6057a152c2ab08b6197a150c2a505420c8a7dccfb91f663d3a7f2c5c10ba53f8e15581369fc311a43384f978b1e0f947cb4fdf887213727eec23b01b93e761638f9d1f8a3ece7d987349fb7) (ReplayFast.packedGroup 6 0x478e0c3818502e205945918ac923c30b5c0ad51df8a0e467a8eed00b00e1476e12280e904ed47661218583009209dc79881d6a3af475c122824116ad475e26d84d10992135c53791d584863b8a8e9c189030a038a8e8c189030a038c755823b01ca431a8e7cf3f00e147361aa8370a39714d42d251c989b6132420c51c780fe081a38ed0ab1df11c3e77087670b4917760a281a4832313dc1a381908bab17542ee854885930d4416483710e1e1c728e2c4e52251470e0a78155002947062f084fb086a12ac1c691a508c2146c32551bf8926125c21a84b6a37b10d42558462a3770ab412e51b98432096a8dbc64d0ca615220abc36b0a26055c0d951b58a8a14f432f51b387fa0fd42c783b2a363139404a51af86d6054c0d751ad89ca025475c8516a357139404a8eb90a3146a636f84b8a34f067c7338416a34b16bc1d283f2a34702d40cf51a189a61334248519f8352467636f8516812b0cd404a8192a337077412c519988b210528cbc073020946561a6868aa32710c424e8448a2e313fc8b8518989fe46228a7c309060a077c8a7425d8ae2073a12cc25d062209628c8c36903ba463e8258256a31b159c0e7518b815e3aa28c4c34d033506660578198a2ff13c48bf5187887604528c2c3411d791e6e1a0869906f51d1e3a3879aa30717cc8c0c3610a1a1a4a89fc117227d45fe34c8ebca2fb0b5c0338ed2a2f70cec8924ed9817a3b62293c4ed0a4d45e60ee8256a2ef1a5c1be51758ae215b43475173815e3ada8b8c34d1d7945be28785288e8f1d1c224516d86ae1a423a4c3330c861a02239c74908e545ae17d8376a2770d2c89d516989de149204fc0a9013d459e2c885bca2cb17cc349409f813e00528b1c1c50405458614182b2a2bf02c42f6913ca2bb133420c515b8ad60e628acc665027e0b9a8abc4d308311e9e3d38690a2ab02c408351538e1e1b8a89dc4f12275454621c8114a29f034412a513b8d2a44ea8a6c6950a55452e19c84eb0b961a0a8a4c1c5228a451e3428230a28b07141585143867a44928a0c435091d02b60568ea8a27f18ec159513da0de106289dc5e31d7944e62f29137816208d289ac341224944761b6911ca2670d8434891319cae06a2897c599075544b634c89f0a257199c4f35129823605fa893c12f033544961b2837aa24713cc84151218cce1a42293c50f0a4d447e0918194a23b034c7cc45278952149a3a4c7490f51446e2cc90029d5f02b40ce46cf8dae1b3a728c36305ee394214fceaf053d446622d865c85cb04fc33282e4a22f077412a511589e63ad2889c4f30339444603483ac98173484888805700aa302a888cd21186a014c6064d21808e01240258d20a21f157c85b479187d21e4284bc10b006a425a886c02b21a23acc24a4e6380c2398a885c10b1dd544262c481d6a20f42dc0798f38a20b073c05c8136a207018c763510188b61bca87fc01d01e63ce487150fd9d8e09440ab80e2a1f715f42a981a0a1f3019477750f7806e041a4bbc44712ed43d675d90f3803e4362878c57d0b5143be19f8376a1db0a4c0dd50db8ae6436a875c6fd076a1afc038472f8abe1cba874c5131cc1439e319828ea0e70f7c83950e5890e0eca871c553216d429e03886bf214d3dae2bd83c9003a154c7b545c78b8e0872870c5470a7e197a86fc5530aee184485590b6a04300640229020a1bb11fc1ef8792a1b700fc1cc4f6b9ed601c286cc551070d40b62bb860f2059399e01e8e66a1af157485b4fa78b063e9a86ac2eb05fd434614a90d0a1a701a476e50d18aba0702867c55f070d43362c0801901ea3cb22e4c4010b91432e14182e4a193163c15c50c780e2431679f81d6a18703ec7b050c18c320f042d346c3800e1b0c04b50bf876e40a2816d02d073d42f602c80fb010a406a85dc059217303ec04050b78046088c0df50b580520a4c0e04fe980a63fa2859c47f20b142a601583bb215207023b4c2770ed216aa858c3431d1542be0588416a15b0d9472950ab9dc21d9c2d350a99dc21d9c7c050a78ed616aa852c4cb0a491116015855f088a0a4c851c72d0d5e0702850c0570b123e9a84fc04f048215f47f650778b1641da84ec55f037e3acc1c447ef8282001a3dec7ef028a1ef284dc33d06ee0c4411a509980be3fd284bc45b027142561a2909389fa066a846c02b0aa641fe2d38caf8ece3aec1c3472f80560e240e084410e5d106e2be8cae882f105c262841a92eb180480d8fc5002625d2832c58900ae090c746501b8b12015c3008fdd03ad40362f286249fe315448068d1c9e6715ec1e090649d8f09446a3c59703d934ee08590451edd327600a814d01b118de7998d1c88ab10f431b811488a31154228498180aa406a063c0c719391d6611585c5010d1cde1b18378897f145c25f87528e6701447fd82451fe11bfe14182ae8d97127c401428b851618e22d1c21b0a91068630c85a2818f031c0d081f91a8d06860d08d430eb20ed4028907e8b5b18642d541db8b8e021e043821c83433504063805d1d8d03261b3837a818f327469d8d4301e242343ac83b50b5a0fc41f78d3f1a8a01447a587370dfe162412081db05761ccc36580c9018e000c3988ebb092a34141638980819306840645091893e279a846cd3b0eb242342d6508f88c204e22d6c759076a350c2d68d46834306843cb81daa11b))) (q (q (ReplayFast.packedGroup 6 0x6e411789f3044603dc5138495142a47241898189030a045c3e38a1b0c261f2447191f702011f1e8e48495144e28542b090468d8b158441041bba39212545138a150ac2136c0c384d10992135c0c48b230f8e0ed41e183cf23de29145c187131dd62aac833822303761b145d788218c363c42362c189030a184c8ed82771f7a29e20ddc0190e061b14770809b023606ea3e3cb23092a289c50a87c7148a012c0c38189104228d477587df148201c435d8ebb070e14bc7964821809647242b0801d00e21aec35e8ebb0e0e433c520842914aa186c77347c789b6132420a8b2921fa061c0c4801506160c740dc822f1646289c0c1803d07220e5c3e3882111ea0404763811d15553b1e00c8189030a012c866910700e214bc35d8ee10376038c8e88123153e2af40ee8ec6a1fb12545138a152392136c26884c909ae43f48338561219a474a214c61308512ca611191c9092a289c50a85611652433487e91d3966a411e30d8f171dcf162c0c38189002a0e442de4b298446136c0c384c90312411c5944b2f96d205c45554ab395ae05945554a1589b6061c264818914a228541118b2e942b294450a8bbd17522c8c26d8187099206245598b2fa08e2cba5efc72707092ace02583c3003206240c290cd00e2441c5ef86bb0a5e1b148fa8a8323a2038c1288b50944f12545138b0a95472a8c5c583cf17712a8e1e983d9170d289e26d84c91dce1052503cab302ee2a8a471c9f906160c640fb8a07055e0a4c4718621144d46ee01e8aae9fc72abc0b88b6c9fb32d241e78b409ed7186c7e94f2b830e060c01d82a702653c3651c8b57168a2b2453747e984ae474a3efc019003e29023eacafd077a2c023e2c7d50f9e1f1413287e88f9f098413487ce8fab1f0c3ea87de9d9b3b342f747d584de1f52784c5811e59025e78680969913007400c8a34967700ec8dd49b980963cac7ec47ef8b1617ea24acb3b092a0ed40c3818917aa3bac3f789f313fe2844111802321c60f043768a0d0d8e43e48fa89f68fdf0c2c18e8189030e12545ea8eeb045e2cec1da818507ba0f6c1e48b23177229246448d431742088c87190f913721ba40808a7d08fe1ee404180450fde2b6a59dc495030e062459d8eeb17ab2f541ea83db170d2f5650883cd14152cee24a8189030a2cec4f98a1b13fe2844308822321c603dc376870523b609dc4fb823b020e036259dc18703120f741ea83db07922c8c5c38bb914922f0c6a18ba10c22088c87186ed0e0a09dc1218b4921ba005456d803d15f305945574a818e1e438a511cbd520262e2a50fc6bb1d76436224ac9fb092a2c8c5408a4d1492186457c8f09146a154c00e8b3b0d7e1dac2d385750af2288c50f4a8189b613240c48187208e2a02578d1fd15a52a064fd8b23092a48048f08af121c6437c54086f11ed61afc30c8fe31785480600c91ff8af63cb28f0c5a109b6134426484d720ce43fc86f8049008a011c5d78b4514f22b5c76391dd85ae083287ec4db030e13240c490479dd61052540d0ff21be01240228bd5169a47ac54040938126001a7f1c019204201c4024804723fa2b348f58a629ed7088c87190ff0dda0114023870504ee08ec8fe91d314c52cee038804716753c2657c81870312005401d8a2b02ca2cee8fe8a2e95f3061c0c48a4515f215ec0258eeb1482007c8ee8d4a964703e40798a4895f328d45228aeb80963daa573c07100962c02564c08301d21cca511c47d076519ce23e8672892b061c0c48495144627cc5058eeb13fe438c77087670b5618645084a2395fa061c0c181891dd6288c51a8553003a2b243b38ee103820a440b68173145e28ac01e8f88959316ac30c8a489447288c0798189030e3bac56486bf0ed616ac30c8d42959300640c3818500e205dc0b6804916462b248f08b20944703cc00c822321c643fc37680050d8e025a50fca5d167643fc86f8049008a2fc45af91eb151d125624a91c88ed3012c1d04495892a1aec35f8ebb0ed616ac8ff8f08892b1da48238551092a3aec3b385ab20263c248fd8f810c0e15d42be8a1f144629145d78bb5168a408416c910314f1288e24c84d109ae06241d98a2316be12445f88a5d21fa40845474a239dfa3b5c0b68ae6943f3b5c5bc4495803e15441c08723071212542208af9144603cc0388a1f0092060c5ad8fe3153d287e0b68187031207bc50f80410029287e0c18185143d288e0c18a2b1fc6296250fd17d026e0aac5754769a08e27cc5038a1f0aea15dc2bc857d1436288c50182d903da440c0f7823b13ee27fc074822321c61da4378872b23fd287e0128551030e060c2d490330ece27e475d8ee1071212548878441143e27fc155803b0275411e2a881870306411c2d490330ece3aec770817713e627e4012910f071212544ff8441143e00ec156813aa08f15d42bb92030ece48042d585c3208d480e0c381891d763b84391817713e627e488789ff00760052900c177143547fe2bb85750aa2181c8ff8ed7143547fe00f8386a0f7061c0c184c909ae04d483d8132a3fb061c0c2847f02b947ee2bc85a8a3f3061c0c48014a3ef095c07146098c1216928fac08301d2025a8f9c615161547c61da83db21f22ea28f7d1ef17420f645d251ef87860f1c5dc51ed870e1c9c03851eb8312061412880e2a3d31b1404b51e79dc21c0a8f2c2d71f29) (ReplayFast.packedGroup 6 0x3aec360876700e2352c02280470af2298c54782df1f292ade09081c0953f170c31785691e81297607c80930ef600d400487b3000629740388049008e2a7c56691fd02e62d3252ec0930ef600dc01a80390f66000c35f876b14ba2b5c35f876b0d763aec5878b41156e2a7c30c85c30b2a25dc6a58b5b0af215a45af862f0a912b5e35f876b21f529765938b210aa218642be85a68ef71ecc0018093161e061c0c48f39081e03e452e80710d761ae475d86011e1e2d043a7801500ca1dea52ec1870312010c00a47b38006024c0368b0f002e007c00e801b1e72103c5938aa70ada08b40e782a70415000e0498b0f00061ecc52cc01f081e2bf2518c733161d1ece5878183031228c452c8ad701ca02ec52e821f045a1cb43d98d4295af29645878ba1009601c4555c6bb1d76297686c873294b303e452c86bb15cd296675d8a591e1e2bf252cc40f161d28c65878009007200d401b80ab14623aec86c8b830e662c9c528c0f9147318645754a319462061c0c286bb0e6201c40768b010af60e842348eab02ba29840b28a62946306240c2804b009201145a28a7904a203623d9c6af1df1000e049800301f21ecc5e14a2980123aaa3d9cb0f0e66007c80985318aa232ba001c093030e060c0c28531000647fc5d787b3202615443b3876b1d761afc1c480710882010c0238ad702b60b5c5b481711f762aaa3d9ca29161d1cce2078b8680072c3c0c38189002e000c00f87b314521ccc3bd8a2f80c60052514c40f17051ece2078b948ef7103c53a45318f662c442be8049048618447d3877d0df214c43bd85f48f67024c0368b0f168a2d5c025861115d62c842b6822d006e082c0e782a916b62d242a7902c8127476c049874d83760c74189806304ae3ab2049ca59161e170c0dd91db00c2018c5148a5d01261ecc5d48b5115c21d348768be48f6728a48ed8a5d03760184021800914821ecc37e86bf0e6a01c43ef8019003629145178a2b179e15ec4c08a4c8f6728a48ed8a5914ba024c58785c30376018403190ed0f662d1456b8f9117691ece0dd91db00c2018c0218a4117aa18645a48adb0e9a2f22049c1bb00c2018c021823b01a2024c5d48b4514623e72049c1bb008629040498a5116a200642c490c6812706ec0218a4100da060c5de8a311f3a28e456690ff0c32006459087b300e2082c35c86bd1e561c1454f82770212024a518c1bb0086290437e86bf00e200645184bbd94922d2400c91cf1f3929768178bbd07922e8252cc1bb23b601840318a290086290430391f7240247c48fa823b204229040dd80431452476c03180610c0e47c49018a51147229742bd8f9d0c5e180452c8765210d480e0dd80431482006403886b90c0206ec8ed806300862c2c7ce8af4a403175458751f78c0e164c5ea8ba9148a2d1456b8ba1176a00641ed91cf1f212f5652e801923ee2f545a88ae10e9a2f928fbc3c9214d29765288a2f147229741e4874ca3eb476c756c06d1d5947c65d48a45174200641ed90a6a3c33c641cf51db948201b4866c1010ff540861e48bd587862ef257cca6b1ff62cd2514c1bb00da01ac5148206956f2d445ab9013168128a603681bb00d6082c1898065063a095403480091482040451483b500da2c3c55b83db17aa0f7456d915b1772116457c4ab795c23cac0b28ab694530194034806b008628a45288ae115062d4441090cc9453010c035806900ca001c5148a8da3ae1f62003ca7d15b629245a490210032020c120800694532c3c2e1856d0b2a1524032806900d6010c30c91db14de298c514857d003201c435c86bf0c021dac7c885a7151e153c3178a8ca3b701ac81086b90c02406457a5021a04228c23a5c74b0d05474e5a4824114f94726292869ca377002401681baa1fb179405d50ed8b2617fa866c0192042020c003c0070d713cfe79f81d2a157180c0df4f39830e062403580149e0b0f8483b46c99e7206fa0a4c4db030613240c480bb0072104a062c2490b063c12003c6c90c02074c0628149000d411e28681a8a05f0f0c8f8501d8012038a7f1d06d070d3f3e2a685a69f7b018c0714fb597863e9c5a44ee789d60ce43414ec79cb60dc2756c185020e037a56ec4a1028a2b723ccc3c10f312f3e0c381831f692a062be8a80971f438c5b6d1e704ed2ca61e190cc9647090c7e18fa695933ab48124a41837628c407480f314ce01644fd4a158056157c50a910e946b0ddc3e24a27946a289c1dd83d1174928d65c18b8f078a2e2a513cba907722f3a50aceb3070d27fe8718553215527e61e083cd170527de1f190f893e7136c26884c909ae2914111906690432a0c1208b508fd3170c7e747c7848223620ddc1bb09b6132420a8187031200cc00a4495863a0c4c3f441bb863a0c4c0c481850376284459187c71786125412b8b4901c6090c08087d8892b06ec5088a27174220845918a49092a28540c3818913e6350c0fb8b6d1fc6005402589f7007a0ef45c349f7844601c488386bb0abe3b845c390ed237527ce24a8a2703e62852471caaf02ca2b6a410c1870312322477587de8377472424a8a27142a061c0c481bb13e620844ff8eeb1416238c47ac58b1f99238e50683b7004a03dc0c481851436184c2c08ac9085227dc39e873b01c63aec3bb823b205e0e1a410c1bb104227e40c38189203a3c5a410c30b063a)) (q (ReplayFast.packedGroup 6 0xaca355c05914ce10a4003805d00b6010c8dd8b0f03060624355873300e62904078840f01761d345c3821f1a86154404946ab961e0eec1e08b8716922b6c2b58f1f081e406422c8a490dee1aac557473380e61fb2003c007161510a6003818703120ed4214867307da46ec3998ba9002a017402c8b5120522a0a399c73300fe1dea3a6c18303121d323bdcb0f0306062478b874d845a02ea399cf17076a2c3c18e818309a20c4c26b818900fe02ec10f85db23f2010c02e805900b61af412a90ed092e031c2a980930e532e0c5a0902914e91c1e02b8a30812700ac0494429800627ec2148077037510a6587802d00fe005a003c003000e0fc44fd4007961e15840039167000e2c3c2b08f11000e0c741898257085219cc02c91d70e0e1ca40398a41063a0c2c3e181ff045d1ca6520830b0626087c039820114691c1e21480090ce6060c0c48707043e01cc05d4707961e10a400480430ce6103c02c80730d7b1c1c5878183031202ec11686bc8e0f136c26884c909ae2d5c5ca8bc3175e42fc77146bda3ae0c7418982570fb21af438384950dd218047d38fb501e229ba383cb8701e229d235ecd4301e229aa339c00313f51256015855f037d10a60018b0f0376103c8fc802d141a284450d8a0b14060edc83240178306062487e4007961e188458e4003961e061c0c4806d002e001c21480030faa103c00a8a4100c64332001cb0f0006001c1da86c5000e10a48f786bd092a090c33946bd968a0f0c5a44673961e001c214831d0626095c001806d0faa103c38981bb14821f64080806111c60f0c5594495975e0f0c5e14429802e000c587831d06263ce421481bb00ca095433991d706260c7412a806d020229043f04429802e061c0c4842900ca0052214cb0f002e3ce4001831d062609543398007076a000c86980171e72475c189831d04aa001c1da8b0f081e0c647ec8aa31f160bac58283cf15a62e74163891a800f001c24a8b00870b0c741898f12800f005c0c48187002a001c0018b0f081e005c79c831d0626010c03480650e9a095433991d7085208b40fe8707003e01c435d86b91d7618041c283870d7a11042978a0703ae2d8a383cad302d62d9235ec01f070e14bc2ad81d716b519ce2c78f7a88531d342148673170e3ed400f91ce88532cd42148b948ce7184c3398fa720c61be2339cb21168210a600e8a22800f125400b81bb148210a40218ba11e7201a4032800688533c5c0dd8a41002e2c3c001806d063a0c4c33984291e72019412a81010fae3dac8eb44298376010c520849500062c3c52286c5003201c435e8707085119ce78b81bb0086290424a8003161e0f84522801900e21af438388f5085310a45d744958006125400c801b0ce61f7c6448a2b0e2607f45268177147919ce5878a59092b1ccc339804b002e000c24a81f30e521d3403886b91e322be402580710d763aec5878f2d0b02103c8678b948e53061c0c48a2e892b012c18e8313030a095c39480df01ca01c435c860109291ca63948f2d0e9b03e43bd4733800623d45874673961e000c47a804b148201c435c8f190c02000c3a686731e5a14bc2c08a55220e07cc57c47298b0216245ab467387363c348eb9108892b2c447d38af481270e1c75981be802f00240dd8035002e000c04984950e6619cc53081f7165e29740b88009037600d400b8abd0e523c2252ecb7914e6160452e4a6181261ccc3398009002e3aac0728b011e122c42399c003092a16447e68b0e892b1ccc0498b0f000623d400481bb00722d045a283bd002e2d5c24a858114de29760768f2c8e67024c58780030ce623d43994a318b123a32399c1d1002e002424a873314f241945444733809203b403886b90c023c647d38f4b175d19ce00481bb00721f52049c0090376000c3398fc70092163c01b80350072005c0048aa301261ccc54d8aaf01f2288e03886bb1d76433a399c0391546012400b87330d761ae475d86011f4e0e1c01b8b0f0a5e157c0eb8b350f6708ec7bd473380e205cc07c8bb88127024c553467380062bd4339873303ee05cc3d94a078c423e923d9c17116e11d3e2af90b48e6700240dd8035152d19ce0048fc6812705cc3398b8a80072c3c049800316160f6c1ea87328ce705945784279806e0052001cb0b01262c3c13c8003003e1cca001c09304f228c413c80030ce61ecc02180650e9e2d223d9c67304f22d24024857d23a21d3e53e80ed239e1d3a391c0ed00e119ce13c8003012601ac79c80350ce6039407687231d562982391c7b31e7200dc035855117861c8c2bb86110ece37347708ab68f6701ac8f5877b81da29f2394c0ed14c119ce001809304f22c3c5558f39006a00dc2a88a0700d601c433991eb0e47404c5e14673808a29f213cc00301261ecc3bd8009007200d401b8a5d01f2186454791eb153e154450390131a962cd455e857902e22fc45bc82d91ebe08ec33987290e5a1c14357827903820dbc76f4673a02625dc3918bed0ce6288a503c009030a1d9c3b58ebb1dc21afc1c48071008e2adc54991e523fa281a55bcab723c52a7e0c28b27154e154c5ca85770b4e1d9c7708f0b02ca2d948f28ad2951f186401c80f9006e00d45878a8f164e2a9c53a8553008a01c435d86bf1dc21dac0e085a7053215e42bb8b99173a2a7c5ca4a8f8c3203e478781850e5a) (ReplayFast.packedGroup 6 0x1a94329864d0caa07141a187bd1d560abc11880b716d2085c00891b71ed616c47a0900c9d033a041b8437f8a160dfa367c6cf02f93dfe2748f7e9f4b16bc3124f9d89d20cac7bfc11d02fd3dee02c805d04a93dc64d88f478686218417e8f4706ed3dae10282030b6602027a3c2fd06860c3c188914906f93226332813f191104f634b813c8c471a5c2f186229ce70ce4739486190c226c417e8f6b1e8e0c447464f6b8d3a0df25f8c3610a1a2fc48c04b7186c22dc27b1c28305c13d1e4308f4713613c5e0488f169ec306cc0308e609e8f0bf47a34f5f848637027a5cf61035d3d1e430834306ee26c2566c4f915993cb602c8f609e5710fc26e414b8a160d84506814b17e12c9e1ae8b269e2f1ad43bd4f1180b605825b8c21304aa3a9405e85f116e2411a73ac67b0a91395e02e8f5e9a8f01746a34bcf805e0ad2593c5f3164e2dc672b9180966b142454445df86da39d20e6c5df0399218659a821310c202e473f4ae781723aaa570c4f915c127b6286865090c309cc7888b7115ce27b443082131cfe172c1968bce9e232cd41098e8c9e1b0d4417983709d83045c7604ee39dc60582782cf470c8d3b8e142810b055d3b7e19686809db319d458f4ec18122063a757c6a5068e1cca3dec5e30f7939b673689e09d5b0244755c1c504653a562f282329a7b0d1c8a442299ade34f41148c7a9d1b0d0c5f2413d8bc204f2736c4e90325373656d87aa995f1a843154c89944e2fc672b81a685cb289c17281a697db460476c904697cb07145eac5e504612f3e27580910d062f2674d877a978713048ae4bbd861e0aba5dcc67d042e0c8a593c50d164d065e05c8196976b13ac341427d84fa0c0a5d7c35d03512ea672e8682974b061c1428e74974313ac19c8ba102fd2d7e06b8b5e825704ac8d14ba19d3639aa5cece61010a2c425ccc9e5093a27825cac65905652e2e092812b0029068e72d81a295e313d45784b87871a105a5c1c3451ec52de68e181b296e3099c139893896d300d47ff4b6581221dea5b1c31706120ac25afc0d50029262e0d98e7d02c1224e4c5814511251b4e369871e96b70a1400a4b5789ea0e34569846096a3049400a44c98992136c0a48418969b00e41fe4b498b460c8a5a2c0371ef1247e1a9891e9683454c166491f86a2247a59ac26712752cbe1438322964f03040d44237846e0ada590cec70ca12c460d98e6100c2037257ec01302c12be61a2874c95e30e342094ae78686099c1398939038a2aca570c12f033d28c627c8a3095bb085c2e44adb8e420dc256bc349017208d2527c345149d2b4e2698412959b0d0c09780b9033d02562758094957b39e42758e9b012908de18b82368c7b18f47eb4ab7868a066a0e6c343039a2ace10982308bef17dc2fc8548955f13f48d34aab806a4412167c3bb059d031602780c48f3303c43cc4aa78afa3f3a4dcc3c713712a8e278915e953f0f048164a9b8abe42a2549c3c11fe12a3e2bd90c08c6f0f3431b441b879a106a546c00b1cd92a261af91649507153c8fd42398aba08e253ec5651e091f3e13387ce94f303448cb45dd8a16177253ac50d226529ce198912894df0d0c8a24a6b80564272533c04f1f7d289e2868a26941b0d6c506477b86721dea531c02b219d298602b91088e93139c3a44977805225da52ec59521c9296602d8f6e94ab0d247574a4f89f2449a526c03d20e5292603490dc948b0d9c7cc473f8c1a160412285c10be91b160c1873e836b06140da440b8ada102a151c2a30d8929061a0917e947b13fc8ca479380d61e4a01fc03f1efd28d61b08e590f42143451381a70cca04fc2484a31833606740428ece945f04b40cf4a2b848a4602513c3610d21288e19c84eb0dae39740bf913f1cd5286e273811d067205fa508c1dd1ee1283628491209417104c20b84d30122119c08b818e940f141428b4a0383c217e475249f98a06139428b49f3949e293426e437f86fe069a471c50b028a069a410c49f09711f7e1ad8e948fb71a5c76047d78a221a6c29447d58a2e3bfc34847c386d2445a3dec317060e0714118477b89d6064a3a6c4fd03391cce2f6813c8e5f199c4e1440b806e08b40e74405880a102c26e42cf8af615447c0801f0ece1d9475d8f19071212743b442cd859e0c0416647299ee606ca362c10d21cd1af60248f9c8d573aec770872e8ce70fbc80244d18056157c1c4442980b63bb21c2c145028e225a13cc187031209e211cc2990381031e15f8238800f01840714003800627ec00391bb030e062400bc0730029001e8dd91f900ee001c00b81bb14820c4c02e831d00b209541c280c700be134426b805b091e061441084290f7a2b341208a628853474c1e083d717490e1602f84d109ae016c24781850fae1f6c56e87ba818f005c58786c503760164189805d063a09545208a8c802f46ec0038b0f0306134426b818901761d34207821f002e47e4021805f00ba016402d848f018e0e14513858b0d790e160c481830176087c0498728802f2c3c8dd840f002e0202049c55f0125005e8dd8b0f0312060c05d85db043e005c021805f00ba01641c286bc800f19cc003805f237647e2003c00313f646ec8fc91bb000e10a4587830b0632017402c86ab168a2e8453c90190482186407886f90e661c144fc82770ad63e7c78f840f043e27cc22c81cf03f6)))) (q (q (ReplayFast.packedGroup 6 0x3d226fbc2951c1533a66a18df7053233a28f1c33f23c5490e26984c508c149062658522a47f1cac1c5523d89ea11820e1c1c30715439e00890e6a47702c41194eb39d660e2a5bcc36716f148e60a1835923393f2e34c868a9cbf13b42548e5e846f0d0c0e2823694e729cc7e588e2859709fc165523789ca1ed209ec34102793bfe2c783aa8baf3bfc25c45c98bae17223a3c7490c861d1a91ac35f0fa91e1e3c386688f3301443cc4a8d83062a3211cc0270471471619891c494bb01a452e5233863a000c2e5830b046948c600e8d428deb015c37a497580c225d269dc0611a7532760308c9c8e97138c3a5522d868a2e2c5ad82b6922f0d6c48b4f01865648b265ec5051e02145a1d8c47f0761311e62383cd18cd32ce24f890890d721ac6598243197948be19b86809cdb39b47244ba9865a2ea2397c72f12f948b674081929e8f11647a3519f8182467a915c35511c539560338f6e9447288c3bd83171ca92ebe0608bae876301a41d85229801e002405d46df8dbe1462902c59d0a9106a628386d50dae39643a981a901e214625fed20517fa03e4651522789a613142325225868e1a3a911c10f0269488627f868e909b138c272884c95c30d1457047f5894e1fd268fc4391a3d18e61438638a43f0f54701521d8bc6436290dcb8b033548663378496a42f0cac0c95215a1b6105a909c13f092548462b28398a41f138c27089ac8f4f199c4d742d18f4e0b42906c32b06522092905c347236e1a3a3eac5050fa93cae142831b050e3caa020c1c90081482605580149a3f0a1468f520782be0452902c0ed01e2307a31cc64f0c71480e24f84a713850366005800901b1216e27184e509c2216a650c07f020931ee70a8e290792316a639c30f060a0ada5fcc32b06520cb441340f5994235a40758c7a81cf03d45fc8c8101ce307a5fcc0eb01de2fe236fc6df034d03d66518c7301ea2ff28cec507233a069a063c053018d03ce9018c8101e6307a901c0f701f22fe24e0c4a3094e2702900cb5b064547fe02f81049bcf09141208d5e90d709141208de68f77128c461474d815e1d323dcc7bb10d6099c3dc47bb84c209b43dd51fd8a0e0d5428c86df035147de25189aaa3eb3b1c0d4519f86ba477a7e3c50706aa467a5cacfc7172947c624f89dd8946277257ec00f15f947be0088009027547ae13f8331023627b4371829a976b0ce436b8e5d0ef62ed4048915e918f05147eb88e2853b18ec14e4893918e224a3a7ceb30e9d47962b8865aa3c713e40ce428f85f60bf414751db80c205728ebc56d039d474e01f81cf0ada104a8e8c2db05fd21860058860a39f002c00480daa23f004c00880d897db0cc4274911e96f3144c5bc41978692065a517c33d06ca2fb2059c4f9069202cc51751bb8a263e8a3b1c76303a9469e19686828c5f44a431790fca32b1b8408b91949e37166478d51978bca2b5a7d6c5451f590a7608b829ca32b1c2414e515d85e20a72644c00b002604e2064c34d019128461b481dd06c214345088c8905c517f675385c30bf9071e0e3915ca3270d2c191518f822613728bfc013002203728b5cecb1eee11928b2c4f509ba101c233515f8b9608ca8aec0b7045d43361b090cca2a70da47524dcd86ae3732164c27f05de0b228a4c36322d51cce1a587328247048c74d8748a28b0bd47408a72a27f071c05b82328bfb14f42fe42cb828e0b2a899c367067a0dea898c36522d544a6317866ea24f163c2a4512183ba3a3a88bc36903ba0bec88b86e50f52289c8c086650be2463a88bc2fb06c2143482381a7017a04fc3e18317142105e60bc86d8a213161c0eb510785122d7a045c24d01153b3617d837c85970d6c33382cb14193a662b48ecc97db084c74c87a50dc22fb2091c33109d2048c0bf510586a20dc274cc33909d61b5c72e8e9897db0d845f650fd8a7a196a74cc77b1d321a0a87dc6d702fd1b8e38586e29f9b158c32d49e586ca0de24c9cfbf0d491ef64c9866713c919263de82fd1f9919161b287da8a6719242998644a1db16ec10650e7801204d2872c25b04ae018c7aa50dd8a1a0d840d350d9868e195427b868ea08f0d8482350d3872e04c476549b1876a298a3dec7bd13622432867cf951e2926c613689b0a19b0dc472d89ec9f9b3f34863c33b1e9943061d283faa17f08640519068a16b159c2b182b4918f051c0a188c6a15317c405e8258a13b12ac21a9073871a3b2a831c5690bdd37366e68692a05f46041b0850d226140b602c8f54a04315b42f74fff83c2096279bc67d1e6d3fc621a84ab09ea0e3423042c58a8617ba107c7a1041e17c48c0420f86b2060472c87a1208e0b1405e8303041e096a774c153029a0052162c35b0a1a289c16281a6965f19ec5974a3d89ea3ba2430c00901b9171e4308a3c8117022c2e3412b89fa0d140954fd9887613727ebc6e302f31b440bc4b51949e0d140c184fd0d8a2a345a88ab69f9f18ec08b91929f9b1ef449d826312190b9628683611cb21e841724fc7855e15c41594fbf89f617843474fbb89f61a3a7dac4fb0d153dc6030815a9ed7144c0db4f4789ea104a736c6b50f51247e09f81788f7b392c3de4861855646223dec7bd1d0a21823dec8610bda0d0c0e28ab31ee21ef417c891f05da218432a8eab0122218c19583710e361b5c73647bd90c20d0c39980e51e8e) (q (ReplayFast.packedGroup 6 0xc6c18a82e1123a2e9c5b58b4715b22edc15f846f131d25de3b680dd076a133c26a8977092241624bbc76d039603740fd81f1160e2bec58d8ac715ee0f3430c857920462bfc3008f9f0eca417458a4789932a0bcc4d9476d81ba0ed43c4876d124311fc888476d81ba0ed43c4877900b6072c0fd81f112ee24843038a65169e15f4777876c94cb0f4457f4921876a29941e88eef1241299618d831505c60ed45a78b7317b60b044ca8611207e2f5a490c31f062a095c18d82e3173e2d0c5b38b970582184412189208edb2d3c5b98bdb17ae2e3416082430aa21db40ea497786360c540f881fb01ba0ed43c4877905c60c7c5be859504ae25dc5a78b7317b624645eb497783e21e245be859501ba0ed40fd877903960f5c18f831504ae0c6c1718bcb16962dbc5e2891985821f4e12189228f1307c40fd80dd039624641da80310f12250c86d8f15090211643e94789876a00c418a831b0f120b8c21489191e2a1f4c4a1c94307820f345c2494397460eec5c447d3a4ce0ed4018831f061a0c6c2b990db1f3e110415981cf2272250c1e08bcb0ec22dbc3e98b4b15622f1c160862d03b20a5c3c14943861a0c6c159831505c62dac5a38bb7155a2ecc5d182c1052e18644a1493387822eea3c4c7891233246448ec3c5161124665d383d717451e2658183b50cf60eec1e0866d00623c54072830d063614f42c984b30fa62d2c5e28b890c223e7c22c8b230566087c0e747618a9e2f1a3afc61117e9072e0ff8b0c81bb07ec0f881ff062a0c6c81b860101ba2dd45a981cb15c61d845d5875f05d20f9c5f382e30f120ec23b0c0dd03fe40dc30081f116a63c6402b8a611f8a3d247d3823b05762d842348faf17c11d7e0ff81f103f603743b090370c022dd45a981cb15c619f418f84d90642133c18a84c71232095c5f08583048607543af82c11e362f9a3afcbe117222f4426384d50ada15c45ee8be308c2110c30686251265072e33e80531fd20afc7d3857503a624745f040dda06e3c6430081fb03e219f418a831b0ebe1d9c75d80dd05c225dc2be90191dfa072c33d84cf09aa2b445328adf00b23d3c5778ab915b2123c02b86771f4e164c5744ab98cfa136419084cf098e166478d8b7d0ada15c456a8ae515722bb27a7cadf099e135433282c11f7212440ea8ad90486415c5744efda03215f477e8ad114ca3d3c57782c11f8a075456c824307ce43e45744f4f85d22b6402b8a611e923e9c11d84691f5e2ba277ec57d0cfa072e0298fe91f22075c7d38b7b16fe08ec77d40dd83e207ec3af87671d7603742ba857d0396499a06ed0370c0219ec06e897703b20aec5b08efd0b32122c33b4efd9e3218047d381d90576075c11d86710cfa11a41d0903896c307ec57d90370c023d3c58d497783e22bda0e5c31b062a07c40fd8b6105c600c433e867b098e13545be8549168615c40e58b5d12ee2a84214810b08fe423a5b0c67d09b20c8426784c70b320ba478d8b7d169e15b42b88b4316aa2ae45ae40dd81ba3bf45b050399df62ec25b0c1f116c103760f880dd16c32c0c02b8af694e32dac02b8b3e8fa72d2c02b8ba281bb07c40fd80dd0fa62bda48cc31503f640e40ff867d0cf60c3426784c70b2a17ec2a4856d0c560ddc29286748fa72bec1608b1a81bb0c6c18a81f103f60b8c81b86010cfa0c7c06e82550fa6246480c82430f0a2a2a48cc67d14e209143c28b588fa7075448c8a7100fe2d2c07887d281bb07c481b860101ba075457b40dd83e219f411d80dd16c2090c5f987858b2a181206ec1f115ee07c40fd9037048608ec18d831505c6016c3c2905500fe19f433d80dd15fa11a41d286690a921814316857117dd41560f881fb06360c54171897ca0730f9c859503783fe07c40fd87650ebe2c3277dc5930c092df633e867b0ae6152255cc55508860e0a48ec23b0c091e265a982c1063e0c542ca825717c2090c48c83a507ce24745e8846f02ea2b8c2148ab88ec32d4c5ba867d063e136433d8321099e0c54263831b0ae60f8c78d854917ce0b8c2ca82c104ae2f8412189188ebf19f433d875f0ec215cc2a4859524bd1d8633e867b0ec215242ba8595206e3bec5cb47618ada15c43b0857d16aa2d7430a90548ec31d848128bea8ebf497c5be926724ca08ec93492610ebe2e146a5861917451d7e33d805714c21bf439a8f4908d21d7c935878920722e7a935c61917111d7e02b85511a962a3c3af860720122f2a934cb6b16ce15445478b6ea4cf15ec2be8b46a4cb16ac30380e0a4c32d1c92a8b4296fb19f433d85730a9215d42c98b7d0b5618645a54b7d96fa49842d5861917963ee45d152618b562fde30c8b6e96fb498402b8bf716e62dfc7cf8a8316f92fde8128bf717762f6c30c878897ef3e7c5fb878924c718645e35261974e40947cf8bb2a4bf3bec2d68bc49fc715442a78b9a885f155c7f1842ea4bb1624533860309293f2e1a08fcaa4b7015c79a5259844a06fa92bc04f04823cd28f3c225092a479c13d472985ae1ca292ac55107763e02929c58b0b2e081a79ac57d1e6905e608e81791efd49462f98f02a49f1794313474b866e173c3a5524d8a220d9c0d9524b828619441788fd68387157c0e145378a6e191a798cf3104e948fe05784168eeb48fc3ba524980b20202808c0192021491e00e8070a48b01240384f498b12) (ReplayFast.packedGroup 6 0x2c562ac925896130d0419d8fcc838700ac0e146df9af6362c1de8c2086b3141c1ac86de95df0db47304ae989de3d5a56ccad91ce52b961b681b295c70cec1bd4adf86ae0dc256cce9b1dcd2b5631d811717412b460488acf97923b9a564c44707152afe0168b4c8e9f00a42af874f07151dfe2e185c504b5191e53385350ba51696160824303a914e62a78615044e16943b387710efe174c29c86469573011407783db00e11b26025801d0d912ac62a985a695530cdc2e784e30d052a9e19f8a30804b155c0124aa1954236946cb83c11b1511be5538d0d08de364a553c46d08d63462550caa11b320f146c44aa187ae0efc6c64a958aa62a3a1c4c02b07112a462788fca951726045684a7786723a0c7734a7187c64162532c0490ed9167e2be80f90c32167a512c2430d791fbe33e87ee93fb19f418f83150bf603842cb82549323165c302497780a2416a012c025070d19be33d859b05b219ba48ec5f313751e0e1e18b068df73c9450983c91745164e07887d88adb184c121892c83431364263841481bb068406e83b51daa25da06ec9770b2603740d081f30b3a1bec2b68b0d123a181c33e8782923b24742d547838c2a18442fd8be88b272bfc2c98783034125de2c98b028f0b007c78747838ae62c0c37dc67d0cf6481206ec0dd13f918f63b8863d0ba1164e06e89fd0b2606840f98b0c8b27068433e867b0792164c2b98f4124be0f242bd804b23c21d922c9c3c90af606840f7859316ce24745fb8d4a8b270f242c9801f0a6249522c9c593173605dc0b8816b171a2aa456a845b1da119de33d859b05be19da2c9caff0b260f248794593879215ec56443218cf60c820d0c1a115ed0de62058106834303740d089fc8643166423e866c83430de437d83210c021d940d083c90b261bec7c085ab0a9e498a3b0c55107aa3f420d0c3210c021d9437e86bf0df615f41bc85930f0a2df40d080490a9a153c3b08beb07b6404454841a18f060f6c0d04783974616543c18bc48f0b0de42c983210c021d9437b8ebb0df63f8c3c283db07aa2e223c2c57d0b4e43cc93547838c221692190c0490df60c841da83db079240647d38bc5174643e453f432186f219ec33c8a250df60c843c1897700921bec190876b0d7e40443b28f191f4e40642be81d905761af411d8b9714ee290c04289911f222b540308785170a3d2480d846901ca3bb4038801b15511e1633e878493232e5c33e8efb173d25de37d83210f06247687a87668f073f8c87845938cf619e4512432180921bec2be837903fa3e9c2c98bc50c3203e419082a9054e2fbc55f854f0036167e2d3900b24890c860248fa720322a2c2b9857d03b20aec33e84d90642133c263859f17e63c6c5d8891d2022295c2058be9154e1d9478c8f49028e2ba40308782923b1ae478c8fe11e91167e0248fa720322a2c5be867b0cf219947c8859f15d201943c18a5720221afc3b58a8312391e0e024840b010a2fa47758aa702161dac55f86bf003601c22c9c6fb20322df435e823b0afa01240ec83790cf619e42c9899114ca40444bb8a710f062a0c54a8aa10816479452d4aa18cf619e48f28bea952b0aa45f58a91881e296a538c6fb06f215f402481d920322df42c989910d7a08ec53289770eca3c643338f4894bf2e7407949778092404415d8a911796297c30c80f900e2006c56182a7081636f455387651e323d24234814712ee2bba532c6bf0ed649924c8cb7d0b26165480c867b0cf229ec5db8ba31f2203e456c89910d7e1dac5418bb3144b0aa48f2499180c201248088071148e006c042910b155925de0308eec923b47945f747838c2a2a9a3b6c60d16451bee1bc81fd16190de61bc80dd04150de63c1891d061a0c5418d86fb0b6216342d9858b05c61db40e5837912fa0bcc4ce49199cca26723b6c31b062a0b8c2b3894112321db45db49198786072c5e647838f06247406e8a170ace0b84502831f062a0c6c2c6858b05c6289412b89191439250633e867b224d247648e8b6716fa1e0c5ba85b103962e0248ec0dd04160374504891d16d60ef459f856705c2162c8328b7a923b19f433d878316ea159c893478381ba1684105465988ae1962304c54d0c111db618f831504ae2d1c48c8bb08df7159c170c67d1ce9072e18683150cf20ddc34f40dd83e207ec06e83b503961db437d911b05c11d7e5328b8d079a2eea170c75f06360c5417084cf09aa123c338475f876a0ba43c18b7d21b611643af8b6b15622b623afc2e90f0611647cf83c10ec2164c18d831505c219c472f92670cf2247430087650b4a181c34e875e923b250448e8acf02ce2a824a0cb3f16f629c47d3491d80ae1d0c7d38ae88f070c6c18a82e10f060eec56a8b4316ce0afc5a1831f0cf60c5474b82570fa62e5a3c1d26706360c541708b6b168e2b645c290230aa218043b285a50cf6184474b8bb08df71db40e580dd076a07ec0f88977123a250c26784d5092e00c4186831b0ae6436c7cf844108b20acc0e781970df62dfc577816715851bee186831b05660c5417086fb167e2b445b58aa5058e11c44a0811b107d1bee93386fb159e2d1c5508b5d058611c414b89408df70b0437d8aed152a2b642a782970c5a1e0c7e246fba0461bec39c899108e22ac60b38aac93230b0433c816713222504334863f1581247626784d5092e))) (q (q (ReplayFast.packedGroup 6 0xa544ab41a18092491a04cc48d1385024e33d86790ade1962002c56d163e19f433c8093034216b401983210b9615ac207915b0bde181c30e859303ea037418f84d9061a133c18a84c70636135412b800514a628dc51d8a4b14ae090c1eb89f31f3e116415b8a5b145a0a6448a4005863e0c5412b80dd0bfa2bcc011822301322efc5a980f704862c8c13b800523d21c0a04cc2ed0cf22bdc87186ed0e0a1b1c37486010aee088c01182431f4e23840ea8275000a0d4453b80988bfb03745f08b3716b2154c54045938ada024c190840f163e19f40d086790ad617bc30e8fe116262c3486f8a328643024c2d687c7064207d42c943218066133c18a8081064239822c9c5930ada024c7f081a1063e0c542fe823b04ae09542f880bd21f21b24337822517ba2eb45aa85530c32496a364d02f10dd17f62b680930b5a3f843e385930066068436489430df617f43af82412052235c4fac22517591d7e0788b53168e18640288f328bfb0ebc3af85950c4a17f448e8b5892872a1c11288f28f8f164c2b685ad1fc2017402c807314d21bec07887ec8df72efc5e08b4b0aa6185492b45938ada024c2d681a1063e0c5437d805d00be01644a1825500e61f1c12088d90b2619ba3e3c9f515091bee2b680930b5a3f8401981a1063e0c5437d81f50102250c5008bdd044a0c8412a87c7150928062b68093034216b47f086fb03ea00cc0408943063e0c54190825513ea090446f866f044a0f045d649f594fe0f0453d432181f60c824a1cb53168e0f045a546fb9fc2068418f831503ea1bec5df8bdd16a6089430b875f21f218945f082571fa11d7e5df8bdd0c2e08945a9831f062a2a1412a824111ba3bbc31246fb83ea2bdc0fa8033063e0c5436482551dde17f631285fd125a136426784c709aa09048ea46c9a1720c822fec6190c2a2f022d6c093034215b458f80dd0bfa1d7c4fa85ad1a86414c5988b3314022cac1ed88f70a9a2a3c3128765040e3c644bb894314d916b636486fb0b5a1d9c3b28ee11e323be4000801d20b6283a2d6c5ad17822e8c30a89fd8af62ac2364cbbf17ba285c5d580f90ab20f0c36449f58ebe068433e86790ad6103c2f7861d13ea2efc50b8a5317562ca45f049f58df623ca3afc1a101ba19f433c875f0ad6103c2f786070c3a27d46a18a01165628dc5948b3693eb088c5298a4b13ea291c07c8aea8ebf0374337875f01f227f45998bdd14722eb24fec75f01f20374112861716622cac0258f32928719f42cb82510c091d7e06e8a01044a28622fec56d0bf919be6a58bc08bfb3b545e5432189b2131c20c41a181ba0c7c186822f081e2fba049c56d161a1fbc58f80dd143a350c5c48093178a15dc308908d01ba350c0498bc50c2215dc5c4855f00560c5418d89430ebe0f541908a1300be068487181c114960a44016808101ca03ec0fa8a7f1696416484f847f06de43520d0c0dd1a86157c3874093971203746a1867d0cf218740d08a1307aa024c10f85fd20c608ec5e38a630e4a3aec30087670d7a19ba049c3d501ba024c6a1466f950619ba0d0c9fd034128763f78b1f09b2131c57f8a1d1e26187420a89fd9fc627f401690b89fc701644fe4f1396263f842bb83cd1ccb18648464a1d963e15b43f78aff079a186433e8bcb1e26399481e8a1c9ccb03747328a009e273c4c7f0c0dd15e53c4e07c856d179618645758ed516052f2e06e82068fdf131c26c84128cdf2f2c3378b4a8fa7110432e471d8c2a155c01582250e3915b60fb8b1f0cfa0c7c18a856d0fa6163c87c861f1e251f4e3e984cf098e19e47f087ee940b090c2c18049218a491a3f7c4d9098e25042b284128fa70c7c18a832104ae0c6c18a8f9705d62bdc3f787d316351fbe7cb8ac68fa72c4c16387d28f0708943b6456d8cfa19ec2b685b10b6e15222b6c20116060c7c18a87ef04ae3f8c3c18a13140a15b450e4fe3863e0c5412b891d162524ae49585f313a1247648e89289fc318848e44fd1848623727e5c0e9171d263e163898e83530d5419584e50352064a5ebc2f517ad3ee618b8309055d2e3e1118b8e9f5f19e434f4f9381424822663c0a7206104ce6848c1902ca331a04ec09d026509e613c81ba97bf007c5ef80709f2300347c9447188e2362a56fc28305c9281e2f690d88d1b1394503868d15bd3d3e84587529e830c9c7a04b619cb21e8428e8b6122d93d0617a83709e4b3f1c1228cbc9e47144c5774adf86562b7a78dcc1f1dfb35a40b88ccc9df70d84471849f23510b4613f82d09d370d8c74d4eed85ee3bd2544c50515113b461b28ea486b3050c1ac4e9b85ee432a741c36111c539d619a8f7e9ccb15dc8464e5b8d621a0a6a5c0dd044a350a5f7c31f17dd2fde058841497eb139c21881210e8d1cde19d873695df034c5774bf3a3e6000a5f7c0dd04612fa61b08cbc97cf2cfc0fa8e9097c70cd4113819297b7037418f830d04612f5e9158e5b23992f460a28d1a979b0cac0bc46cf9efe04743674bc98d1a0dc25ddc12124952e7e27a84668d130d2c2f1868889ef13dc34b85e323092e6e2f18ab2972f1a5c0c84b91869a067a39bc2f70e6d066627e8198970b0d1c1594b81877a308a5bec32d1e192dee1af8cbc96eb3aec5314b61827e19942494b5d8a1e12325a7c46f1a21123e287848e969b0d9c8744b438c0e16f259fc3651e45) (ReplayFast.packedGroup 6 0x2dd437b4ad780be0f8c0404a0581f22812565c17302da335c2848d189593133426586ad1d8241ca563c34d24412b0e006800902c12b068e28eb90d55147619587190e36396436b851d02d205fa55dc5e1247d2ad61938bd68bbf06142ef4aad80522b22552c04920210b2e17882ca8c1315dc3044a9f80923e9a222c4a908891ac628986b093cb0cf44f24a9d86c63bb24bbc3c112ed2a6e2ed8adc93173d844c54a0b89ea282a549c34524350c6618c8f2a95170bc48f542c9864e0b22543c213232d097e16b825e950b2f2428b4a83869617b489b4a8181623a5253fc679232529ee1768ada94db03dc5c74a6997521c6a51bca37239928ae5159046812f008c04b81be9497379c5254a5b81f608ba52bc01d1371294e1a58b9a9497327c1218ca6948f0aac17f4a4386d20baa51fc42324a128ee6518d5704923672509c63b142528e62879168922b0be448a42b185622b541574a378e3239643d08a1694671b5c8e249439286320c113c227044a31e2516c5070ca128862718ede943b0cac7408f9c942f411c85491809427045c72f4a0f8f421a4e28286929413128c2354a0189fe2e424fcc4e3245d27d62838bae93e7113c7ed46df844a330a0eac1d50dbd270e277913c93230d5c3a48e6f1e81142e28581450cb125f6198914492af1a9475e495386c643ba4a1c2270446352249fc58f202924ce3f68919883e10743fc491583ba3bd2470c42311f5235e2f6869c8fdf108c45c47d396be096a3e3c3670f351e2e76381a68ebf13b41c68ebf095e134c23147478bda2b5a391c5110711172610d85c88e3b107c25c46fb828a127c8ce46d3893e145a0cdc33f09e6444c33e819a8d93140c23546b18876053c24846ab893e27e233ed24d0a122912096c34d09fe04b48d146778a0a13843588748889340ac224437182fa1b4c1b846759cb21472337c32709d64512330c5111f32398c0d9465986aa17f67eb81a68b4b1b5c72e8e731cf61a022c9c3570fa915e600e8049215607622b7c5890ed23ca4922456d8ad63cec2024537803e0f3c02491ec8a13021401a8e6289cf3984182819c89b3011439144d580ca0eb2263c417007e350a235c4e10a2d11162879048871313bc29442d18afe1692149c3ad090e120c202427580be410a0f2c54f0a6e40920eac1d5183a0ee460d41d587a60f1c6bb409988b23bca02ec4e30a0a396a002c6c904ea07540f280050b26026476a805d052603745818af316262c1c563855300aa2a7a149c1e505250176149805d1daa0b441c486110b561d9c7f08ee1073a0c3426390df147e3c2c516802f0d56290c0ce8fc0873b00b485d438981ba2ec459b85531f021d9c77090e32186295a168cb130c2216ac58187651e323fec53441d583aa164a149c67d132107960f282758b26168400280dd0419079658f80050b26072c3038ed501ba0c3418a831b00ba07541bb867503ca3fdc157805d01020774019802d12322d9c5b58b6f152628fa0f2c515047603740728b0315e62c1c5c78799146603ec53441d59daa2c0c1e08b06813b139c3a340998d923b543648445013a135426c80dd099e131c83381d50df60794332809883cb1b2404e84d501ba133c33d878b1679075606e846908d611b459e86771595027600285930d920e2437d80dd0cfa19ec18684cf063613542a9809d0ade399c2a482af0aea166c2d4848d0ece3b840ea895303820794013893f0cce2b0a0eac5930aa6001436486fb0cf619f41c4809d0ade1524733859b088a075413a846b073909d65b582931559075613a8b7e813b164c2a980050d9211141c486fb03a2037433e867b061a133c18d84d5056202742b585490aea166c2d4848d0eca270c4ab8f190a1207942fe898112fa11ac1ad82d0813b037418d830d000a0ac437d809d16ee07545f5409d81ba0c6c18680050562164c2a986c9088a0e2437d85790bfa15b42bd8f81007a1d9c3b28ee11e323da44c08afb052a05dc52d8aed1442019c0858015013a02022bcc0dd06360c3400282b10df6255a222c3890df6164c00280dd09b2133c26384d5165a2dcc2a9871d174e3e043b38ee11e162ad47338bd90cb243440de802313e6103c2bc43898df61b242c98005088a2e3476a80dd165a154c33d8679174e2a6c7c082910cb21d9c75d8ee10712125422086610ad215e61128bd2888b1bec3648593000a1c747f08aff088a2dac2bd8553059e3e048198a090ece1d9455286ab1e322a2a222c5530cf6133c26a910d088a19bc1678bb30af200ac2a9867b0cf23aec7708389092a070422082910cc215a44fa466f8aa619e45078a2115363e0414887671d761f4c1c44445888a2c0a2bcc76723f61e2c5db4445888a44342a9867b098e19e426a857b15363e0414887670eca3aec78c8389130211043af8ac10cde19842b485788ebf2b1c355c10b005e1aaa38eced50d9115e655d8ac30af21c7237dc5930d921bec76a8933174d1bee1e283d71daa2e8a364c00501ba164c2d0820485df0bbc882466f8cba3ddc231465996e60a545ec45fd97660a545b54593961a0c5433d8b1f000a0c341bb867d1f5e164c2b285b10a91164e58f8005062a0c341bb85931f5d16b617990cc8b2718843f7456d81ba15b45928b39052e2a722b6cf21052a0a6455243218ac218842f7427581ba2cf41498ac283ab)) (q (ReplayFast.packedGroup 6 0x6840228e671b8a08fc615801d21a23b843b386ef0f020a54220845903ca0f746d6445d847e30ac02281a121b611641f4c1771b5908fe063823f03e2353a11fc45d1b5a031c0d080451cce37142a783e9008a399c6e2829521a206f40118c85081e08fa1f4cee10ece1d5c1f4445d808a399c6e281a10a9e00f422c90db22b6353c6de8615044a0a540de86ed1dc21dcc3b391cb0ba5031e6b08045018e116486d82978136353a063cdad018e0f5c6d040c7834216840228e671ac215f46e2854f007a2c6458d9025018e1d9468c8601021614cc615805b002a1bd414b8d93203232ac20184d5090e1172299c2ed08a701b410541a1808a399c6e2854f1ae606846a790db08b207ec0f78dad185635841ee90f10eca1dac30086bf20322a946558acb190906866b980451cce37142a7803d0342026c6b081f518560074229845922b636f458a8615044a1bb477087730ece174c29a85a688a707d461580451b5a114c0b68d1888a700f4085917d00ce0b5c0b080150a260a5c2298ed509190a5e01e8275951a1aca0d0c18d03ea30ac1e483e8831b026c6b040979daa3582022c18d1b6e025c6a781a104ea364c0228469052e36b46d08619078a07c46b0907d1e910a5e022846904ea364c0d080971a9e06346db8f9f1b8a153c0f88da11ac20f045478fa91e91011613a8d93031a36dc6d08619078206346db81a10a663e7c6e2854f04ea364c2bd85a70eca18040c68db7034214cc7cf8dc50a9e025c6a785731e3e110413a8d930af601146558cd716322c6c0fd81f11ae6358414b80c715ba3f1468c8c85057614e40af8dbd035a15b2299c0971a9e06842998cd684eb068404b8d4f008a32ac66b82750a6736b40fd81751ae509d61f184d508fe07ec68c81671ae506860c68db719ae30ac00d81a104ea0a4e1ed8da084eb30ac6b080491b6e368430c80f9214d08e60b88d728343025c6a78cd702e207bc6b94097808a32ac0c68db719ae009c04b81a11b7a08e43b38ee121c6103c64242399b6e08e46c98a951b4108e604d8d611b6e167411c85370b3a09442e18604834330ac04d8d611b6e009c0dc8615162a3b843b381a11b26167411c8ab102ca15dc68c8dc123ba440a11cc3b5057106861e489fc812f36dc11c8ee10ece026c6b085531b422a3c6c9859d04e901160c68db70526353c2a98097008a30ac1f18d931b4225dc7d48a8e808b025c1da82931a9e06346db804501da43fc29981a08a6f37042bb8611156114ce0c68db70526353c66b8027162a1bc435f86150136358426c816515d60f7468c8d93149236b204bc2931a9e06346db8cd7004e025a15ecb15044a2db204bc09b1ac2025c64282bd07d33b546c940978aa6025a15ec57b0aa6103c6de86150e1e2c52149c18d1b6e335c15e801b185607c414942bd87d230ac0f883e9185606346db82939ac2406437e86010e6a1d9415e818d1b6e2c6458d827500be0f8c2ca8dc103f61ecc30482931b790fa60c68db719ae05c46b981ef1ac2406437e86bf1572368215ecd9312ee368213dc1f91ac208f604d81ff1a9d063611e8d4f03fe07f40c68c2a847b026c6b081f9185607dc0c6cd7302ee05c46d6871319ad026e04d8d93031a30ac11e8d850ce636dc6d0861904f632ac4fb8dc104860af407280fb171e321215ec23d1b0a0634615809b1b2600cc56b427b831a30ac04d8d93047a36143398db71b42186412090191f9603c437c8c850e0a103c13b823f844a36f211ecda1047a32ac0c68c2b0136364c11f8dc121f20ed41f48db70afa399211fc23d19560634615809b1b26160c309823f142a321401680fb211a36dc1f48ada847f026c6c9818d1856017c1da83cd1dba36da11ec18d1856026c6c9805f1b42106c7fa8db6812f088c0748083012d06360c68d850abe368407c8536831b0074024809b1b2606346db8553047a3e9c80c8dc1195643e41da859e847b007437b8ee10473438c58a81a1990a103c6de418d803a012404d8d9307c206340d08cab0482136435d86b91dc2180458a81d71b7a14bc20790b71909068604d8d9321f236845028dc0831b06346d683d91b41063604d8d9307c215942c78a4d0762335c0b28d1883170f3c6d0409b8342026c61583c31b41026e0d0809b1b0a0edc6d0409b83420ed4576858900ae2c5c01985650732110447b80e51b420efc6d68f9f0e26371466b802704720a6437486ed0dde180436387050f02075c53381d9047e08f465580fb190a088c04d818b031a08046b982bd05e61c5413d85330f3e185c34148f795da06841da80331b420efc6d68f1504021c4c3d9cd191ae6059c66b41a1834223dc61541a19b420074576858900ae419407c8dc10342162c35d86b91dc2180458a81d70f6636f2576cdb70aa62bb45798c2b003a167e2cf8da095e72bb447bc8f71b412bb66db83c11b412b7630090bd203232aa47bc589205232ac47b8db70aa62a3c4ff8765217a321247bd029195623dc64290bd0dd21c945318d8507de103c6de82010ab22c541128d73004e06f466b82951cce371247bd0651b82162402b81b9012228541118d8507de2b7457686e90c02075c11d87e9046623dc30f8dc895db008c2c58b1521ae36f46e2861b1cd12b762c489ff1b6e162c50a8d850aca2d0a4ffc61913fd2b6e8028f151b26080468c8d730e86) (ReplayFast.packedGroup 6 0xd9c28986f516991bf628991c3036d0e4e5348f40816b028c05a8014862b13e40aa91c31d9e0e4a0d8c513086a13e40c181b11cc2139c8e18315202d1be61ab8f408d1f116c34746f58a1206ca379c43b029e049483c46ef819e4112363c36d16be06ba229c6c106d613e40d78e61029a133466384530c6d1b0606791ae8d7f17b4742845f215d1a3e22f8d7a8ce7138c28b46379d9e3fba2e9c0cf0ba510a6774842884f70d9c13d90828c13066405791988ba7032c76781988b57397436b8e73142639aa04bc50f012d16a615d85a887270e4c8de45a98ce2199c01244bd871a12f431d8b572486172c56886ac8b3f18ec34185978b962d5a2bec51109e614a22bcc51b0a9115b619691cc8a9f13cc29245398c763fc2226c33b1e89112e22584bb089914de49680c1117114d616385788a6718ec917453185f24582297c36903ba095c51b831705da284226cce590f4228aa268c2831709063e740818e897b13d45d08e6b022e1e7478b9070813b128c3a4809d0f3a12f438b8a0889230bc4179894c88bb13c43474453998e4224047441b92ce278432189ee851300ac1444411815e0d3427f85e11f7e2aec5e18419155e134c8d083df092d0fa621191aa859f0b3c08d812110910b3e418811d12a1074e120804f03a50a5e14c8f0503810a4e2619156851313442af90a280a7014c7e4427b898206ca13ac5bb238d08fe1e1801d1e1108f60578106847314447c241e5868a1d320d0c505018d062e1af8a3e827713b4257852281371e8472c850d0136069a063c4230e95026e8ac8a26812f10d4254849080d70db453f404782de05ac6104045895a3e32018c20b00620812012c0c71b6e01146c28025079a3682012c025185601146c2801f008e031c2988db6808f026c6b080c71b6e01146c290131b82165c0238dbd0b8601ac303809704a217fa04bc0c71b6e01146c280251856007c6558a1f09b101ae06385ab1b6d011e04b8dad013635840638db7008a36148098dc10b2e0094615801f0aa218542d3857b1b2601ac6d0878501f21cb43608071008e0ecc23f8d18812f031c0228025012e12641fe409b804a30ac0228d85003e031c6db85510b3d00966d080251b7a04ec6b0809b1a9e00c40638db70afa01146c286190c6e062c20d8c851b2632ac07d8085081608b402f8f7908222a4a012c0c71b6e04ec6b0857d008a36142a886150b4e495c3b38cab1d7601640128c8501f602146d08f0f00023f7479a413b818e36dc6d08619008a36142d587671d7607c45318d4e812f025c3b586bf0eca18040d08d93008a361409d8c2b003e031c6db84d9195643e415c8dc10b3a28946b041a1808a361409d8c2b018e36dc16792551b5a1d9c75d87610882068204bc0451b0a031c6db85511f0216a46c980c71b6e15f404b41a18af61d9478c876908d212ca09dc1a11b2604ec6b081f11a9e031c6db80451b0a49545ba8766834304ec04b418d8512461a09dc13b1b2636840c5c0c71b6e15f40228d850aa22a3c30c87650c6e2b74642413b831604ec655418b808a36140638db70836368209dc0c71b6e15f40228d850aa243e46e0877d0c22000483f40c7818e09ec61540c7818e358414b813b03fa35ca09dc0451b0a007c09d8d4f0316063437b8ebb02ee36b40b8816b19ae346408591011b8a156c1c3418b808a062c6c2418d818e358402480451b0a007c0c687250e5a3c64360817700e236b40b580e5034234647cb8d931e9211a44ba418d818e358402480451b0a007c0f2852f0aae075c0c68dbc83cb01141c38d84834303b4655418d8476031c6b087e91ebd04ee0c680c7808a36140fc8c2b031601146c281f31a9e031c5ba86ba818f031c66b80451b0a07e4615801f03ee35cc0f98d4f09b205ac6558d190a12285464240c783f230ac0fb8238808b04ec61580451b6e031c0fc8d60818f01146db813b047a30aa022c1e51a9e04ec61580c71b420fb46d683b50342364c2bd8045047e1d9478c898112ee3464655850913fe321211fc1e51a9e154c06383b503423e046c941e5808a07946e2845f16760ab4725813683cb031c1da81a11b2615ec09d8c2b07da36b40f28d1913021cd43b58da10c32421a0f2c13b185607940f88d6083cb04ec61580c7008a042c0f28dc50a9e016c1da81a10dea364a0f2c45f0de5068609d8c2b0ce60f8c0638db68277011409d8db70e2636b40f28d4f03fa06820f2c09b1ac2011409d8db70e2636b40fb81a182ee35ca09dc13b1ac236840d08d4f03ca07bc033823f1ae5068609d8d61034229446c9413b818e0e3414986b90c021af411d827500da011401e809b1a9e0a9c01f8e4b22aa406409d91ef206a32aa149c29704ea031c1da80450ae60a9c5528c85071a2aaa13ac2750525068603581a08527168422942759ae609d40f28067047d09d62d0806d041907960d081ef1ae6079411fc16b1a310796022803d021600540f28dad08b209d20f2c06d018e168424c83fa8343031c0d083df1b5a1674022803d02ee05b46b98d19021645f416b80151ee607b45af91b88343031c1ef8dad0b3a01140d08d7302da34648be82d714ba3dcc8818e608343031c1ef83e8818f011401e8e671b8a153c0d080c7047e30ac22e8d4f003a4344770876703ca456c6de86091b820a4c7c08d9300d63bba0f2c45d1a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x38406f8bfd1c9617b411881b903fe2a2c579421f88f203a403b833d06ee0d9c209860701be087c22a8a9b06c60dbc6b48ca31a1e0afc6ab8d471cae367401282450586246a15fc241057e3cc40e9447981d201dc19e837706ce0d8c867845581d201dc19e837706ce037c5fe441381be2a540708ca31b3a091449743f98cd60b9a1d2c13708a90dce0e28fb91cfd0a8e21a82cf05460202167c033005e118a151c05b00be450214bc4e304571394434418d8c960e942d983f881e7183471640a582a2063203bc0e9014a08ac03b84ab06e629ac07486970956110424c82fb169a2ff410081fb01e613042668479004a1794725900d1e8e104c2f88f9f052e107c42687df19790a5e6a18ccd1b36367c2ac8027052d03ce0748f0717fa00b425580810022017c78a81fb0402001421a837305f60cf424b85e51c9640341188f511ece0c748b240a5845601dc255821f014a2a5406f8ca31e0e2ff429b820103ea07ec0168d990102185402f8d9b081e0a8a052c22b00ee12ac07483730a262d340d98b9d10c23c54079407d995203b46144077845603a41b9833d059e1a5c2ed8515096e16ec19e849905fa0bec5a68bfd00ee01f40fd85e51c9640340528231026e216c2f88317230e04fc5f88cbd06b6223a167c0e906e60cf416785db90c2037c8bf85131ec22e747a98f3d01e50b3e28a822b096e087c5fe81f503f60f9c1f68afb0547328c6ab8d431b1249746bc422b859e10d4074822b1c960dcc17e82fb054616ec51280df1e0e2afc2f2900d1fe241cc5788f671f124682151c2cf01d208ac725837314d610d434b837305fa2ff42f284f5227e0204008805b00be3d448b5849284570b3c21a80e906e60bec19e891d144a037c7838bfd00ee01f41008ff1071a41cc05282a307e641ec5dc85ff0bb62b741158af315f7108c4eb4af395e6328a48ec0e906e62474535c86101be144c7b08b9d010203ca52fc3d314d5247616784351c9603a41b982fb1e0e2ff405b82010102004402d805f1ea2124c5509007152a3d9c48e8d9c859f392c074837305fa0b3c51280df146e365c0788ca4944b0cf42898b4d0366053c52f807d03f628948e18085045d0b3e4e082ce8cf744cc07445db8cf6176c5ed4aed995a2bb46d14af786ce144c0c281b316f2023423b416382c6300c60c817518412bce575853695db108c29b4a8b88461fbc4ae88511516260a575cadf1c66184471d4adf8c1a185471a4add830e3b6a56dca4f23ed2b5613f811b22b92b4e1ee83d118890ab691e82ad1d9503a607489a495a3282475c8a1a9487130c56940e981d21fea2ccc5990b1a0fea32bc12920e518ce32b8a4281d318cc1a18adb04262f9456a8ad109ca03a413988ce95b72b5456884e501d2099c43e4ad78bca3aaa56ac633154a073456d4aa584e6275a529c4fb241518ce3fd89a51c96214c2728ad71c962a94529885312be18cc21189d723822b52319c4230246275c3198adb84ce24ba529ce4b14a6214c2728ad781d222ea56acacb13b5048e4e6812313b52b46725885295973fc456a909c954b2a943fd4ab994661d4a552c9a51c962ae455288ba9573214c27280e89563138442c4a1f943e234a557c4e309ca211a555c4e509c2210a552ca531537107c4de4a5382ae294a035c21300d52a5648c842313750b3e09b8ccf1b2e107c1674a9395262a541dd8b80952b36341ea8c1c952735dc6be83c918352a3e0c38fd8947f128c46040a5947e029400a4a7f80c23b4a14bc62d052d294e24882ff1ad11246529849112e129a613982671279294e2488a5294c705640a8801494a70bd44a24235846608d40f7906094a30bcc4c24a49896e36ba33bc6770fc7128c400467790121f8c33b88008bd70a0c17545db8bd6176c2a44a3f947e00521f9c3a50b660fca48bc35706be245a04ec1210139290e1ca923c947f3d4c83442ef864e0bba51bc4a3139928ae17a84a3150928961888f611ea5288e289836d1cc206cc0a78b5e943f230c321888694270e9c1fa46b78a0e1adc4fa4a119f72451c15a4a05838a39fc119868516c5280e00880090271189e2fb862693ff0a0c4fec1eb148527de1c684af07e927be0f48e8e8327064c12a4761a3e21daa319ce8514a615c4109818506da29fc50186330bee2a6c2a4463588721d8221fc635022610fa2f4c6a51b4517662f485d90a912796804825693c344ac4c649818722105a4bbc0b51d6d25d6749874892cf1b5c511473986ce43ba334c6690e7214ea3aec3550eb921ee1aa835310f52546820815c91ef07f411847d393ca07dc76841cd86da06142f28343042607348588b2f17b602dc2fb8ba50fa522465d28e7702c1212632e8daa9063035c51847d79d6e1b147ae80a31dd21b1a3d9c38d096a489a3c2c2f316411d761a888908b3f167c34041a9866e0d8427185191e061d443a987a11cba289c91786830c5a15fc2aa85cd0eb903a60d480e901ee47f23c0c0b91d611df61b182fb21dd0ac61a181c505060ac23b5c4b11b5d1b0e38d8b7c8b2f13bc3eb41938222019c0b040218dae0082084c63b0b2d008619c84eb1ce6064c08480210d851da614182f914211d9e27586d50f2a2f8c773474784261d1a3b0c12720e51d5e18882e48e970d8c17b8ade8e6b0aa4727471586221f6a2dac5b50c551c3e3778e608deb) (q (ReplayFast.packedGroup 6 0x2d664309248885310a479690809667081401891d695cf239c73a896c8f6713d436b8e5d1ce61dec7358ee7022e024431d85cb0832134c27a87b308cd238647091ad15cd1fb633388408deb0cdc41246a989c6138452789ac8bc72a24432453b89fa420c37a819c897f178c59989a488672b2c3f643ff8a761aa421983ff097d08de3bd8e730d021a0c04881170c76172c11b4b57883e46aa2f1c5e312bd2d4e05885e5242a2a024c0c9370b52248a2f1c5e3125d181603c8106842f18ac10b858b0c0924461308269122123e64e5826f11f1255e06786ef1f26260242ec14d1a3d1f465448995141a21723dac34306de14542f29139042e1ed4302858b195d1ed6350924e8bc7178c27c826913ae1dae0588ad682eb13942828cbd1b9a1a4c0ba8e6c8bc724bc4af82670bc62d4a365cead242d178e1b787d10a2a1b2c2f189568d9711e4365836f0a2a1dac35284790d96274c28192370a2e1d4c36b921d0f6a3e744004b5584c21f2a573c42310a1255e27f89568bc7178c57349578bda255a016c02d1ef1264e1a3865513260642558c4e515612d4e1338b530fa211e44e983451012138c3698351159a1d4c3f388010e8a25c25a9c26710120d4c3e888f708f2140c1a186cb0ce6223c3a982ed16a51f4613087d096a7176c3da4b4b91fe46c442a4b4786b6265a25ac515240612d46d74b438bb61d4a56fc5e515cd1c7650489ca86a3140c1a8832d09c60bcc56f42e5894e1c7213ec27d05c92cfe057810294ab13f452a41b18ba606c2322cad30c892cf6183905095a72cf45698b12967b0f2c1eb83d9189129be6d38c2502e6334a508c0611de2001a502cccf197e05b4601471598ba31ec1e28c4e8c8b311c62d45d99b3636c41e68d7e8017002c80e407580f601d400a428782163d0a0f3c34b2272085405885ed1d1606de083810300e6038a09ac1150dde06da056c0ad0696071417e8a05142202a40f382850269079e17e8d3d0622394a09ac13521b219545028a6f013e0a1c03985d903ce458a119c0b10466426c0fd81068553191434b837d0e2a0aa23abc0ab020d026e72c87570136411c0f180bd1f2641a400a4b3b8c963efa59cca8f1f252cde20b803f12852cae7c98b2a96630dac36081af1662040a599c3671ca52cc60a68f92965f19547f84957868e255a596c38d23652cae20b8419072e100c00a45e78bce294a01bc34d09fe45d401b4b298ce21ef40124757862e1d5a592c03d1cc52c8e27886990a512c8604280e296370bec80045a5867216922cac59507552ade1a28ab7024a331c0ce4b198d3244d258bc6131b652c4e7028e2907a63172586c3af057247fa2cac4d50b2a3b5412c456d85da15b2583c13f012d11ce27191a686b7127c282835b0cce11cc25d87d49607139456a4473941a051c23940c98d2e0322445c7210df1114e0a381451115029e3608453019628c431b8ecf060e029c6638ee922a1246e31d891a8f8b17c48c846d38a061b4a01dc03b0f892bfe17c8f6295e709c447747618a2a1d82576d1c50f692b7e24f8a8492e30a0c17c81c5055e3f3c53742b3862e0c241594281850214ea3b5c1910ed511ce33384728f4f1e9c4b84ad586c21bea556ca0d112d1e1e1ae86fa8c7b18b431e87868a3b0d543c241678656139428383550a3a145c542816723392a563d08e5903ba285a0f8c07f020d03f60f880fc8bf317e47ff46899d9e280233ac3691e8916be2fc85ae8cbf033406880148ae3269c04e899e8a6319e40c1834d06d20a0c19182191e6e07ac0f491b7171614c228ec32b0ae214748e686d502de19d22b8ce49065614740ba91cc89ef0cfc8f18f5d198d11562838a9485531a5c1a086890bc613dc11885710552197c22a4a9589462eea545ca091d7239d2535c0e10d3a370a512c4a31205259e76a92129163129c458494b9b3a090c6ab4933894e26f22d7c5af0c511f4e91c88ae82cf059c7a746238c421f4a28ec4e50a3900ee31180e50075249630b8ade923b2a54499491b86622b52364c49b0d9124562a981c0889b0d8c22645a988d216a224ec49d17e923de23c89d291db0da448a455b8ab62ab203bc0e500ed18f62aa863c8f170d543c548dd8a0a2d8246bc3c31e11235630a91e6911f138c44744d989b21d42447c32d1509197e7d6865e8fbf13941958a848fb307145da47cf8686176a27cc26111f9139e08e894a836313e428981b1014e139a33dc7f90be61f62311c623124a09c446a462384d6098c47646118be6268a01dc2730f9e09b446e4037839e00ec01b8a008c0716247f645ff89563e8a2edce5d2296259a29bc5f316f514d619e914888f301dc3fd40e98b0e14d203bc0e900ee450c23c452d89ea0e5423144798a6e179423c80df01d20cf403b837d0a5a08c40fd8bfc8a6f11e406f807715d911e603b867a88ab0cf42f188f70c45104e7a9822e87e7180c58a40b7871a0fd203bc0e900ee14541f98eb1016e084c19e823106ca288c872841304a20d945b888ba88272cfc0f88bfc87e7179446b430f89462622161c16b1a5d0afe2608fb0848b18446ce421f8a8214f490c407780ee087c12280e9067a0ddc2dd9177069e392c2f2900d0be20afc2558af1071a0fcc2008604857f216c51b8cbc848b03a419e807706ee0d9c1b18311061e145434e8d3d04890636255818c848b) (ReplayFast.packedGroup 6 0xdb473084cd163e06bc2348ac315fa064c2ef80bb071a3bdc6438d870efe408450a8d50889b16cc2dc854886ff0abc0068469149e1d821a8c17119b10abe28a822b0d49064e18b8192801b0034115c291215a008210ec50511c248dc0dac5170ea61b5c4e688531cea23f2061c3470bc23efc329864d0bee172412c86250b2246da006c00d13a60a44791802081830864834400d852200844e98a230186003424c84a3043a2732006c51505220084060800d1446144c1b681b308f21a846d7847f1b2a06d427a8131072e12ac7618d870c76141411584e30a2e1d4c72e8e6b245e288440f422b9b460edc4df41db8aae17043ba85d0836b14144ed885315a22732006c2910042144c1b685151cc203540da8a23132628dc1a38fbf05220084329864d0bee17248db85750a2a264c2f0867f0c0e003411d81db1b4e36a42e0822b0ba21dbc3bb85f48457155c2ac8d7b1dd635120edcfa5096d030e4e9851501861a9c0ed421d886a434a0edcda3025f275c21187fa81870a4401085150182264c51b85150d4a11e46d1850511c21fea060c36d0de604ac5af90bf0df9021e06088c480430084061892f097e021a060c8c1155221c2043c49f067611a428a822b06ba051447187870dca12ec27184e50f520dfc33281db06c60a0c17b80c11d362a748b082af1f22019c06e815d0026061c90080870caa1cdc34e8869159a04ba043c2f70506139426f833b010e04f484185e2810f137c42d8197010d076e115878709c6076c09e8b4683b7076c527835d11c61b943d4878709ca11a43e841db86ba238c37287a90f0e138459a89e2825f0bdc141833b03062b840978b8301461bfc06e844d03b61d6410e85431ffa2a740f98624845739440e2c35b112d021e0cf8b950a8e021a061c22b004224bc25f85db0d52030c3c3816709c609841a88a4f09f2071454082670f6d0d463c386b715be216a061c5db0d520d4c24f85030186293c3dc86d30ea61b5c39985e506a218f440d43518d962072061c5db0d520d4c24f850301861b4c3a986d70e8a1ccc7258351118a18f440a435186863e7440e835112e22032399c5db16861aa645187870d522aba2edc3471f7e19542ed8e4b11762ac43c345db868e3efc32a85db0e661e1c270826112051cce1a38fbf0caa2d0c2edc8a30f0e08de27089aa8457008449784bf0e6608ac11b8e4b0bb61e1c0b384e304d2219a2edc3530f721b4c13488190bb6234211bce4b155e1e1c36988a5101e1d4c19c86d71cba08da399c021125e12fc11587330e96138c4888aae8e971e1c439473390e6293c35bc35d11c639643a887870d92138c9078261120909f64508847113908ae0108469015b145435280ac842f012c5ef421190da227473a880e8183045c1ae850308d21e1c0a284bb0bfa0dfc17686652196395477a40218042274a056c1910ec1008610b8827018245cc010813d042202b4253817f82fe276a056c507015a138c28b92390ea21d2c4c240ad8456141c28b9239015a1d42108c13d146e2ac428385170ea248e4108874b12fd084628385170ea61b5c3a89239015a1d2c50d883c815b1d2c4c34021925e45cc07280ad004228dc253817f8fca214a010c4e30a0e145c3a8874b24720082056d17302fe02b44ed8a07146d02b68b9817f04fa02b4399417f84221adc24c88b9146e214c3d284350caa139436b9007022e05fc19a88fc84fb27643ef885484230844272882304ca2142108d2390a0e145c3a8835d030214dc42888fb1306084419a836305ee09f235bc6b7122522e68c189d68043260c010883c8fcb2b2c4de46b784ca27c2060c217125e12fc060892f027a22e435b87fd09c61f943fa909d159604bc3d747e58a0e145c49a87e48d6f04f423c8507175e1b8472c86d70ea21adc27182e5169626fc097909c8d6f141c5d786e11cba1b5c27a8435027a11e435b919f083e1264299812f169616944294533886a427480389bf0a6623ca45cc92f11721fea3f2d2390fc922e609e87bb96da28dc8cf40c18f76145406f869d14d6030465647bb81be03843dd8b2f123a367465180c1818219ea3ddc7bb09c2272c59387f68f7728dc8cf867b17d115e624c87bb0af222c2413c4bf11751f7e27285368f6b17cc45c45db86860cb43a9875b14f6176a31ec7df05da18f210bc21713a513e60b38826842f26943da8b6f125e12fc28a8b550d42085c27c8b70842f0d0c10b88f689f314543508345149e26b427c82178bca44e410b924e96e309840b3882496ab14544c989ad03ce13e24d6c479135a098451249ad935a13841338b54935b467c3fd431186220c1489c88f68f6b2dbc49784bf0f6a232a3dcc4e309ca20723dac9ad11461ee43da8b42935b26b44514a8b89ca138440a49ad8f72079c5a148f189c2230a3dcc4790f71211e27085368187138c27088c4809b23c44d68a8b108d0086272835d0a0e46748ef8517009a030c3a98e5d1cf200825b7c9a513ae09a44974b6d89c613844e7487396da09a4130887296db2284132886c9687098443a47bf919e108c3df463d86862d0c33945cd8b9a18f204dc361013524d63a587508c67138c27089348af313d41c684351fe24694319864f0baa15e25b5c54521f92d9e7c98604814f029c2e98127035e3c4407f44bf897e257a5b1c5f312b92d867b28a031e95))) (q (q (ReplayFast.packedGroup 6 0x4c644c8a0d119904ae05a819e8187138c2708904809b289c86e8a170cca259a020c44f0809003602082910042084c746804106860a440108213001a1454026869d228604ac06188f708f23b6410e8b1d0ce904ae28a829100420034020804d0d3a450c1a18213018623dc76c8b1d0cea0712061c2910042010410980b11cfd01361098eaf1d0a17b439a90c6808300340958a4f0186013424f8041052200840988a250a0e0d5419487850ed20c3a095c0c3009a0104906800d093e0a4401081310a0e059c1aa8785025504c62bc88ca818701341158adb0456013424f84a3094e145442289ab135e26744c98acb136901360d28507009a0d5406184e30ce648e437d87531cba11cc51085550b2632f42bf862d0b8219a2061c04d034a08ac14880210262293c06184e112060ca42d687691311030e1158291004201040d2804d026242541aa92390b263f1c8ce8665017a04fc85f8b8b036a030c4cb413182ce14540988ab1132621a2098c167247204ae3b48840809b0694283804d09c6145c3a98e5d0ea2396491c818104560104303829100420d8456a8cbd0faa437482386650afe04fc0a080bd0256293c84a90bf171606d4473896d066e27e42e6805c8257397436b8291108a04c4477404d834a08ac020804d149e08dc91c812a809b08ac02684e5108901360d2923915aa0132098c1930ef60884773404d834a08ac0208291004201340c18345149e425409584e1241e25b44d486791f7e06b42988369050619341558131169104ae84a812502560d841488021233a477c3ea813f017a199485f801502a206d61b481e90bd505460618972809b08ac28a804d1326269a026c1a506c2141c1158041052200840268aab0bc2145c8ce8cbd0faa1d4c09f85f10cca1b5c2e4815113fe294a0d2c1a50456138c28285170eb61c8400682910042228c2c98b7d0cca23b444b41a5801a069452788f10a0a003411581a5212a045c52780410522008428b875b0e4206d445288770b260ca43328f0d11da22620dac7530e8a0d147df88a310ea230c31d844b04da0e0455d87c0834b08ac0068515034a264c46941a58a0a2a2c28b87530dae084440d8f9d1185064e2bf8e5d1cd618b472e83391dce39ac18185550b820a020a8cae7107104c63358ef480830abc09884b5032607941488021011e00340a88499138222c427a8191086a141c14b81b500e6010468f8129027e118c10c80bd034a1b8472e84a70a6508666d18b1d163e040c2078fdb1b7e121c30b8d95077e26ea0dac1310326054415789c1052200840478c2d14f20104094817319b105461488021055e04c425a8469163a2c7c0c981e5011e003428a8daf1492110427a8191086a05446d18a790082347c09480a5090211ec23f847719b200946ca84010b0a06d41ce82191b7208040ff90b5056a17bc22b8416843318641e0897b109a1f4a0dacda3163a2c7c656810300a23f6c20483a31b0e36fc3988557076e00a46e54151855e04c425a851503260a440108a49086a11046d78b1d163e0394616810501a2368c0838f931a3e11ec23f8fdb1b2a361c1e182168263064c1488021011e04c40a88499146e10e432b4151832601fc14880210326023c0988011055e368c0f280e5001a30b408281b506d2077457f82f902a23dbc1a88d74836b36bc0068515036a12c40af8d1e836b30b46d783b5001a0a440108469095606d410c83eb07ca361c6ca801f11ae15bc6e182511ac508666168285163a2c7c09f91870432081c106824f04960a8210cc2a702d635d20efc619171d06d655888bb06c24672047c219019a100c050808e826301d4082810701a23e4a020cf93002a0e5c0988079008106b629e853f0bcd067628d85fa832706742208291035a064c24c849f13a610d40da83b5071a361c15682891aa1064e0d6819d1b5e077c006829100420dfc0ee836915fe064c21bcf2723b50dfe4e9815f070a346a10ec15f17a1077e25581b4835b06b40cec22b033a1f8c8fb826d1449067628a800d04561a946d784b706fe077c6b183b50522008411d821d068a13f40ce8f5500ca1c1c6ca41df8a2a08ac352800d052200840ef821d1eaa2be21bfc515096e0ed411586a50ec20a440108cad043a42545468b8b03be0e9c6b190291b29087651b821d1b4505d61ab8174868f43ec3a941cd8dce40520e4c3c31c4106d648e8da28177034c1b68f6b02aa053c37e8f93018102b60e48bce801b02b400684690522008405d84b50ec2073442e838d09ea0db40da864f086e18e423381310d8e2d7c77482df0f45073623486710c7206d62d785d50b6a189a05dc0bb035b145411589930d4102ee28a8291004202b405d86a1068e17847df84fb0ca619342fb85c90c4a16c490540bb801a11a414880210176035c5a891f1015a0734281869710b606d205dc291004202b41b6851504561a841a38fbf0ca619342fb825b0bf2168a056c2af017602b400684690522008425a8761076a0e342208d1f1b0e2d7c14481c91aa102b61488021055e45ec05d80d701aa034c006846906da06140d6837f015a12d43b08b1f076a0e3422084f51122361c1448d51168a07245af8e63022639f4233840120c6105a05dc37f05220084157917b001a11a405684b50ec2064c65080ba832723b40ee900904b102ee1da82910042) (ReplayFast.packedGroup 6 0x26c03a816711361be438d86d7238a204a0b3c075026a04f445e413581360d7c03a824f0d261e9408cca3310a5026e0108075110e067c057917301360d7c28280750232138c45181350726129c2e58b87114d046604d850500ea067c08c91731135046619382f51b9a093c0d288bc813701d4010809b1102027445a409b80ea067c010809b151604640b388891106128c29b8885027a079c10e416786be14148e2897d0daa1b5c3d0875315122824460889d027a231208cca8b06be1414405881509460e7429b880f06a6206204dc075033e00848b9809b1112220c43f84e1094614dc44283970601026e8b9835f0a0a22d427084a3073a026c13e83971149026e1af8505013622fc1ce889e81370d7c28280fd093e09f429b839d118101d64978507030200841ae809b09c601d419c8ad515a227340b3895b1596253c2538237197a145c91c923523be04643a88753048e064a0b3c075013600842718ad50203471436b86dd0ea61e7c110407590a6067c010809b0202138c56a917302ce256c4a48075050a129c4a74167833e02bc8b9802101360404271835d02ce10d44d282850df20e4c24c87190b962f0c51a416795aa274a080c1011066049e04e884e8203138c8b980b312b225242518284816702744e6409b813602cc4ed8167027a2692059c02112be471436a87a11171026e4298507033e00848b9837f020206944d38961064e1be417a85ad0e321e2c4c3813f0136098447f409b8f42289c33280fd015e17941a4819701660c440938235013504061bf819f004207a41c083a300ea1044080826913b110464ae894f1512129c20e85d68203067c0578a01022e0d74283832705ea09a48fa89bb017a129c1b8806d02010e8e13489d08703008455a814516c62fc20f4d17307020e8c03a861103d226648c084a70bad0e8e8b989a0870345cc0a2861117e10dfe1ae8507033e00841bf838106020e5c4e78b6d12c20e761938a2a872f02bc2f08abb069a28047df8a03007a46d4870903b1f421042180c19f01fa00844e4895b09c20c021c0d17313490dfe1bf850704d2136438e437fa2e6267c30884e109462fa20d2c0af034901d6057807486a704f440e421d9686226a0cfc8bb0a0e067c1a9821d0ff60dfc498839711ee274c41488d915962d5c494437f8ff60e0447b837f13a50e061c0839789c62b521c0c7fb13ea39643a886ab06a6215410ec92f043a23dc4e987fb06ff27d472c87510dc239741a9819f05ca276c27188fd245e14e44de421d9c960d4c10e878709c6098c489421d843a0d4e1a9892e83b700ac0ed435386a604f43fd829b84ce26920cfc92f033e1eec0cf80210ced067e1a9829b0ff604f44978a37233e13940cf429b86a61784563863b05361fec497813d0a0e27d472c8a370ea211ac47e8261133d0a6e47b8197022e0a6c4e64353917624bc1a98b2713ad0d4e3f083530ff223dc13287c886a71fe42f9814517e10c0617a83270a0a21ec4ee8a84853713843648431093611220dcc4e30a060c9c17a849f0da6065c05c888f0ea6045c18087091cba0a6c34181b922bd0d4638b8afb09710d1e06b8688868b0d143ff826d12010d16139826f0f9501d63568403213a12ac1c6863500ea284c767422189c61b6c11089d30a2e2b2c499421d8fc21e1c271880884331fb442f41c589ce06b608d8121108505d61a09148826b0bd41a9888e81ff17b485740fd81fe03f409a817522e6127c28184e30a2e1d4472c800d129a0034915888682eb03fc24f8503026a138c28b8753001a11a428a88350f662b444b14135826a02bc07f80fd001a05d4270896b12c606962f08abb158e117c5004175801a2b54443413581fe03f40068135027a22245818836826b03fc07e800d026a21fc581882e826b03fc07e800d106a059c44340fd81fe12fc00680d3068a127c28180fd09c6145c3a887530f421b5c598810316ca06b207ec0ff097e003406980fd027a2cc42d4894681fb03f407f81c481fb03fc25f80fd001a0d1424f8835241a13941ad868d02ea164c4a282ed043103fe234849f026a127427185030a2e1d6c39081a501fe45cc56a86f9114503fe37c9173133e029e3a68305033202bc05340c38e9a0c940cc81171c9602bc17a821d06ae0dc403680ff0ba618cc13080c2826b04d40d29173068a462c1a341a59582214a09acac1026a04f48b98868826b11a428a8135015e462c35081a4868f26d455a88d2834b07c425a4135958221a4560813510362ad4422413585220d6c4158347104a04d40d28838868f098442242159116211209ac36b09f61784058913f15062f0c20c8317042a134c77481350d7e04da07ec0d306da084c0588a8101fa09521a2c0d3167d0d0e0578b3f00b2041a19bc0cf2102016c08241e983d2268a187c6191b710c0e29e853f1ee90bbe27a8b2a855f47c45cc42ad89322b4a14bc61b0c450a2619f853a80d706140354021852200820d4c50d03510a161a98f2485072bdc5a642818846272a127c7b510f1068645981a1115d08de28383470a2d08ae55688ca8297251c0a58964843b141410e422192be1d244e6421d86ae2a1210cc6650f8908468c085f10a5d07a620e8998838b00344a641a5834a21020dac2251be506b6506882c834b283472682ee833f138455582670f6105462e580030809)) (q (ReplayFast.packedGroup 6 0x1fcc28983150bfd031e06a90be818714143df851909c622f205ac09d010e01741b781830042145433c812d016a017404d836f0a2a1efc2f440b586da144c51e86a5080645c437e8409068d027602e89d30df21c7c38b812f1041021e04d805d0042027428286f90e3e1c5c50480871e4622d2043c05d0a0a0bd41938dcd0be202741b7800d0042145405a86a3010e0db406981af0e9a06646ba810b0612280c12f8160810f02d4282805d0df21c7c38b8a090e36397404d88c5117e06e404340b5a316027602e85050df21c7c38b8a09013a11e41a2409d8a0a017437c871f0e2e28244e9882105021fda04dc0b5013a0084283805d064e0bd41aa91f5017a42fc8e687190f421e2c09f8ab506de274c6e6916d0be21994061800d00421454350809a81870d347df91890b92116c76780bf0752237205fc34d167502d602e850705ea0c9c8e6871f0e2e282428e897f00ba0bd419385071b9a17c41aa91f5017a466c010409d80ba0bd419391cd0e321e84283916d0cca37342f8802106aa47d405e878b027e0dbc00685150d4a0dbc04dcd7522420bfa02ec9a50136274c144805d1175026e04e80bf00ba026c27189a50042127c16586d30eaa1b4444b833f09fa420c39c86c51eba045c176891f0d8d027605f805d013602744d2898906b6274c14488c280bb026c199809d134a008402e813d150e0d9405a80c7139a138c3038021047623f44c281a92472083c20f84990f2a030a063c0b50042269404d8333013a45cc1b2880109c600843f39239041e12643fa87950b3d02fe3be89a4816b269488b8020813701744d28077827a276a02ec9a522e6141408c80770cfe138c04e833300ba127c25389d311ee0a2404d80b50fde14643a98e5d0d0218ec7f881a110dd02d651f80c710e1026e4d2917300ba127c47b89d3094e01dc19981190a0a02d404d80bf132a26ec178827f02cd02fe2718423018e0d64474409b80ee04644d2917300ba127c47b809d1396138c2118359013502d64d2917300ba127c47b89d3093201dc19984e302320cfc2828021016a04ac3a887950a321a043418109123902d615d809d1396026e28280c702fd017603b8333013a138c08c89a50a0a145c02e87531cba1a04320863f0136274c14488bb0a0a145c3a887a11cb2060482390dd2302289c05f81410afe17041ff409b813600844d28077066601742e587810a0a04641658995018e23aa04dc077066600844d2805d0b961e0404e81190a0a138c28b8751067e008404d8ad513a604ac4e6409b804202d406389e30136233a05ac197120501de4d29173024e01dc24f84a713a623dc14480b50316265413f82f1121e233c0c989c682cf059c516418b8042445c46740b5824e269403b849f13a60a248b988f70316129c45d898511fa02d44de4193945a0cbc0b3c6e302cd062e03b8119134a127c4e9828922e623dc0109117031501de4eb8077023226940c982891176108c25c87511cb228b44c2419393a60b2c4cb89d3059600843a3827111d501de09381930042269419f8119084612e43a8812b00ee09c40cbc09b10e904ae3d08e5909fa411c86e9181144e02f409f85f10cca42fc4f78ecf014a04aa0c9c127023200844d284230136274c7258efb031709c443a4127946e04644d281270512274c165873903160bec4ca418b8e72392c13882fb11d5049e09388cf1c9621d41388118824f04644d280210316272c22a81268317269421184b90ea239645168021222e26120bfc021222e23a20b3d09d053a3fc2093d117132904660c589a48203462422d84410d1e35146d381db1b5103f6738838a816b3fc484e832f05e209fc516863b2329026e19f87d68133170c28d4021925e026c05a813d01fa008424f89d3094e05fc51b402181fa008404c84bf01ca14144298ac1235a23dc47e40fd8042026c25f828913a60b2c3be8984816b026408080990042026c14489d3093e02d41a887a88187276c4de84e30b3d026e14d80998232008425f80990186064c09e809b024e13d419b80fd06be14140b384e5238a145c36a84990f421a4433289d3086a2d3435886ef1f260b3c08341678326214a08cc021097e064c08c8752824f04f4282885b024e28dc28b41278ea61b5c8e2812710a9026e282923702ce026c36985171006129c3d784330ff9026e04d875282cf14140b391c50dae1d4c50487f68327030c0c5d1730ff5030e01084bf0186269437c81190e3504d676e86248187008406180750ff5030e01084bf026a462c0c58a370042462c28284bf0a2e030c907418b8eb61c8437c8570826b0d7c28281348133008425f809910a6471436a87a1016b2a244eb409b8dae2bb204cc021031603841af84bf052213f41449173067e420c75a8803013619ec3628f5d0146127c2208693016a10a46d487a90086309c04c87171b0212e448c8bde8317008425f818b0326178c10a87aa83270d7c27291c512fa1b543088a0e8317038401084bf0a2a062c8c58e4b0d46370c2f9861113b2027403a88f883170d7c01084bf0cf61a4c3d587210df21faa0b3c7b7013a1ec209ac80109c20e743f5410190a613940c589d6814f2d9c377409b86ce13f419f8eb721061b145b040758362029a010c07510fa01d40108881033e00840b3813501fa040404d80751035059e03a8021110e) (ReplayFast.packedGroup 6 0xd941bd8031229e0324183911d0316023c2778389002a45bc2659206831701e401c810681930d941bd830906fa0324097c25503ea0412064c52b06ca3b14571813708b212bc1b28ec515c604dc293837b06120734018911d0a4e057c68d8d951b46361c1db88aa816b3e1c434403180ba0d943cd911d053a199405a803111a627a451387a90dca3a0a018c0b50062181c14e836503ba452418489e48063017401884eb016a032488e812f13ce062c467412f96360172018d17300ba00c458d8864816b02d4018c607006102d602e80c9223a0a743328f8f05f60df4800912d119e02d44f1403180ba13bc14e836503ba0bec76691491fd60c243e19179025e402474e8031008a41da064ce51019245cc41a40c980ba44747288887053a1994728805d06ca1e6c17182d905ca289c3d28e5d14ea02f412a8309019225a473c896a85cb3944172821311c90b9614e82e305b20d9412a80bd0cca29d2171c05d06ca1e6c88e829d1ca23a44800888111ca25a43328a271ff225aa167c30f1b450b1605e9046855f198c26686ac855b13c402e429d85f60da47a6830703ba0b8a14dcd1d20da067a0e2c583204d06b60e281ad105d0a2e08d812110b106864b4811b03410a26144828b1c720edc709428b87820eec70642899c3e38041e68e26850b0a146958def02d63142142c2851a4605b461e428582de05dc60642819a4a30fc0b68df084ff09f41e08c6684fb09ec0e483d7077e314a0e4c3db07b2072213dc71518f60f741e38e1684f336cc61390991b21098e1f3905884bf36a4613816d1a2d091e26190a4846f3e3c0228398846b3e7c74242339a2a30940b28cd28463355c6838d5b1aa60f34455422182ee34420b4ca0502d205940b98d1082d330840b48c08843b14f41d94087810e1522107c4c5210906be262906e835313bc82f9168834325a40908856819f185c71f40cb948a032c0d08b79249a053c0678b668343274c3e3804d0336276c4298b350f4a397473c8ee711fa172c119419d87da041a0cdd11d125d062e1b08a7283032bc4266866282cf14f416241019dae0672031c14900c648cc0804153828a051c44a4063829228a40c3818303120054914806300b2019402180030b960c74185823104760dbc74881fd13f62c1457a8b0117e603e43014149830e03447c981ba824b2a5c4fd81651589040600185cb0991032634d9124817306ec13c831d0616000c2e5823102910136144810106ce066c19f8153210209ec0d984c11d6a00d40b380c9009a20c45af8125041d01360a983670366130475a80b9033645cc010809d04c601320b3d1730336392c10e818b02ce060413181a08317066c10e8e4b22e606a40c58265035d06a60cd8e4b043a09c413581a8843b0cfc89842159ade30940b88cd282a705340a989768203066c080420f89620abc006884884130cf45ea41eb924a2bac30986191c8907a6058841721b648ea0f3c3ef1e39076e1e781da801b003420d41db801a10ba0dcc00d112506c60068798835f00343ee41a9801a236a0d3c00d084d06860068804833f00342164197801a25e20c9c00d11590636006899a831700343e64181801a242a0bfc00d085505d6006842482cf003449c4161801a27aa0aac00d0fe105060068954827b0d8428685ab0f4a1b8451381a70cca2c1a097c0cd14c64022096c12d199a1864668412d98ea330c6668a6d19a104ae09b80a50965049e68d8165185904662568a38821300343244101801a2ca206bc00d10c50356032905681a711bc2388024818f13bc5fb40b381662bcc4d940c38c8a0ab40618b13079e383a061c3db243d02fe00689c48177367c07c8c28816b25d451340b384e609b4487409d801a243204dc00d0c92201a04cc26b1365017600689d4809b003449d4037801a1ef2010c807001b00344af802100ba126404d80370132027427a84bd238a046c36a8ba11cb21e8431d9203086a01342328461007a02ec458409d8166026604c89da8137026402e8499006e1394282849f13a628dc27a843513b62b2c2d287f50ea62a6c28c40998136008402e8037146e2b0425389d3137a13ec1c68ff100fe063404c85c88137026c010836500ba02743ed803709ca141424f88f7016a28dc8e286d90dae1c2c3a9851915f61fd43f3891b1fe102d6401909107d232ca04ec1750137269401b84e506ae25f2043c64b05150176282805d006f00dc429405d89ca2ae428b4037806e00344af40378042017417a809d010e031c28283570df21c6438d871f0f42397438b916d0cca00dc271888f1dbe1b4c24c863b13a646ec21a81551d9e401a01bc03713b5021e04d88ba806f00840438a8700ba0c9c17a836f001a145401b85050df2373438c85f10f4217248b68665013a069409680bf0186274c8e080d306da031c28986fd238602d406b91bf05fe020476a8edd0411034e043809d0186274c8e0805d0a0a0bd41938dcd0be200340108a87006e0d347df85e10cfe181c04d88b10201030e043802100ba141417a83271b9a17c404e800d150e00dc1a68fbf0bc219fc303849f020102d61b68ee903d63a3c88382ea813b017428286f90e3e1c5c50489cc810f0084043809d015e023c3a6914f0c6d0276043809b00ba008404e84790a0a1be438c871f0f421c5c8b68665016a030c06387fb05ca)))) (q (q (q (ReplayFast.packedGroup 6 0xf644de430f894226f2183c3c913790c061e389bc85e30f144de42e5878626f2171c3c113790b361df89bc85970ef44de42c9877626f2162c3b913790b0e1db89bc857f0f6c4de429b87ae26f2005c00b239d076e1e6829a838b007c0ed402d81f600b2027c04f03890ac67c2805c855b453402e429d890a10fa0f3c56503cd032e065805c8337066c02e428d9632017211cc23900b90a26156922485030f2c4de416f82de0a0213fc4a51379034e0698b4e848308942ac824104ee1c0c38087710c02191a13ec213067a0d94191406f80de26f211bc4ef046d09ee2848162802f01e400b425d8ce2096e0968024847b016c7888f9b02b908d632f8258845708f4115409f813e104a07fd15500ba2a8c11a80fe84ab46d41d7417782da297c693416f82de05dc16141d587ea07544de424b849e051449542458026004407140a9988633ac0b98df8801702a4772800a8187030c1fe89bc847f25a417a89b2847b186412242319b3618646d8422b962e36620b7cc5b02de303a0fdc56b1e3d07d60f3823c826b3bbc09a4197832e0eb20e8c69b0191065e82b8fa50765064e257805c831b2ba402e4181948a01720adc36d1f3201720a4c3fb029226f20aad11d00b9053e1fb8a93137905062278a4281cf0be415840c186ae3d0438c87a105ea143455a8a270f1604fc332809713a502fe261924080cf07d40fb81fb017e0ff4033838f05c1019e033818103ee07d405f83fb090e45a2033c2d703ee07d405f83fb02820604241848707fa019c0fd81ed07223f6c073814f23862d7c06040e785ae019c0ad81f11e4e039c0104141830a3e5479c40bf83ea07dc05f8ed5029102fe76a80bf0282060428991688283050416b80670302074409f82ed031a1994244819302aa223486e86e50f52289a0aac2ed059a1c3438886d70dca437429284f109da22cc50d88a882830b5c03381fb03de06040e8813f05da05047ca8ed302b6063400986650326065c40881551075065e89182ff225248b20c9c193032e05562868b410ca1050616b806703f607b40c08513028208ac57781548457413488e87ac82830b5c0e8813f045608c4084814084634134425422b809a212a0fdc1f5030207dc16b8067218216742cd8149031a144c24684c303f5085e291805c83f7144c0f0c52500b906360ad8113091a143c05f4141832e0634164814083033df40fb81f507f6060416b86710e5e00920c0c1f703ea05220a5c96913e2190c4f14131986a13545ff408f811e04be8aa8e9104260cf45f381fb14b5023e064869b06ca1e6c88e8031011e086c7c7815f029612bc098812f1156343c4e386170c3234541908d12826329e427b412f829612bc7c7812f20b2032434d8365011e0c241bb814b095e04bc100851f1f1e00c488e815f0ce2086c18f831d0f3603941b78131020607d412c8e9d0bde060414481fb046217641718385131d060679d8fda8263080407d80bd00da0bb418b911d026201e432f413189323e3c0af867122a2045c22c8289045608642e5817d15b21b344f48e590f421774098412f829612bc7c78031223a057c047821b062e03240828107049a16540978a9308b200e48a8865e825f3e3c2ca815f0d360d943cd83210ce200940c0812f039236746c883c3184d0726309860d1b3506066048d0f078634320a5cf8f06ca023c18480c90d361e6c88e803103020414068824b146209340e4859503c242b40a541e182be097c4558d0720ca34320e4cf8f1659052e1238f8f02be19c427683b50b2a05247508465022e009412f812d0c1a052a0c0cf8f006244741b2808f06120ddc11d80e506de01fc0fa82010b2a2a840af8671004a22ac6838d0f1a2634342c380570c323fb20a4c27b04fa072413f8c50825f054c4f0412da2562652094c07921ed023e856803101923e3c338812922461a6c1b2879b223a08ec0af812f0ebe041c08180050292023c21c915103c20c1c20b8377007e08040128b37025a086408d88e4825f023c0558f8f006244740af812901921a6c1b2879b01ca0dbc0c3843922a20c1c18d828d06ee078411f8181025e147c2ca80fb042d023e0478a791f26181400a423fa00e14b432d421782be45947ed825d1d420bc20f0ce99200e2e7c28f840482530d943cd911d0062045c8b9808f1f1e085c0178f7b002a04a40f085cb029719c4012821915b227a446989970596052a0f0c3651ef60324276869b03020b9411580fb04aa096c0f081f90202116455089bc8457105c22c89c2842f3e3c2208365223a00c40728105020e034428481cd006a3e4c09482bf08b212bc11581cf0ace2a4c4558c091a16085c686422b80623e3c8b980c90ce2041c15f851f020a0524257800508a2102434d80d11f260d9456e8375025200d4072911d0a12073422c829d0f3608fc0678219064a446450586d50f4244741158e59058908fe338802513c2054c6048d0f1a1a341411f8d16819f36f430680ce85e32a4c17842bf820a03440838f93021e04a401a836509da032434d879b22d206bc26791d315ba0dd415f840f1d32118215fc2bf03020e54106916704050bc645582e31a290a768818e9d20ee073c10240c986ca0dec183911d006203248a7829d09de0e248b7820f0996057c20a81151f250b9637383ae85c7342c68288d51a250b6614588e4853b) (ReplayFast.packedGroup 6 0x7e4027c2651af100ae0b08c608023159c0168d43002215942b085630b6e16e429e80ad1be6381c71e8ddf005643443748601037e400c15c8cbb1d3a013a0dfc011005a15840568df30ac638f42b38d430aca381c01590d10dd218046ef85b71c32015c5308fa70385013e0278c611bea3f541998e3f1f1638b20decdd91c12013c65a41b5837e30da056c567005a350c00885650ac2158c2db85b90a7a152c1019003037a039474e80ad04762d6451d40ad844a06d43748601015a375c5308dec815b08940da86ed0ee61ba43bb8601015a298470d860d1fc902b60728de31bb6378414a873f0c1a32c44b480ad249106f62a585630ac2159401680110ace350c11281b50dda1c1437486010a7a16e410190030b6e3a744a582770c1a386c5308de0836b06d40de8df71bd5070e11d8f6d1c7506d60158495036a43441128e3c82ef3e4478a40fd80560e2a074d00f0d3e11741828e86812f161c31683868077089453240218c1a170412185830be900460fb8201005a159c2b285610b6e16e46a183b501d200ec58a86e90c02025c2dc85b70aca00b410081f70ace350c07e801101d2158c1ca83b50ac200ec58a86e90c020084378872b0596156c6794021988a37646fd8a9f14c2008470440e981fa004401682010aca3e5c0748c4519da059469340e981fa0e6c0088499005a15842dc853d02ee03a41d8816519f103a601681f701fa3e5c0bb80110ace08042b283b51a86158c2dc854b162a0894378872b07161104259847d01d2111c1ea40e999ca33040748cfc82ef03f40088567005a08046a185610ac6317c6318c05044a0a6422381c281fb159c01682010aca0ed46a181f70ac2158c2dc85410a9605dc1e980fd18be316c58a84431d6503f60bb80fd066637747158b150dd2180454f8e2d21f232e40e98a670576161c74b8e3082ef03f47018e07188a376458a82250dd2180454f8e0921f232d4533858704fe38343bc817681fb03f47018c45060237ea07ec0fd06660b2c70a40fd989e0b1462d403b8766381a008c0110ace00b41008565076a350c0fb85610b6e16e42a58417006a03f425b84b3078626dc240850902163d940448397020a00545b4829105fa010c0e0803b0dd208ec3008097221206fa07ec54b088203f40df83d70dee2a7c0b08f6d0476298470c8dfb1d662c521ebcebb1dc20e2c58a8e0681fb152c62280fd012d0f0e0fb8011040215842b28567005a0ed46a185b70b720f0c62f83f3012d0f0e605806f037e35e41d982cb044a1db48078e1a837f37641658dda82c30f0c7044097988a313c61b83d114c2008611d8f6c80233e5c2b3802d040215941da8d4303ee15842db85b90a7a105c15c8eff075e3e2c008853d0a96058425b8441012e09c45868020812f06fc378872b071631146ec8d2701d23832008c011012e439c5b480af1b362ff411287c887ab059469943d398c60ccc71743d187a2313c61b90a118c10f4616583c3153e376a1e7c53d16190f2e3068d9c876738641658c5e84cb307c1658d88805b16dc01689d681af306c1728d76813b0c6c612402d8ace15942b0802d0796105c91f923b0122099406b8acf0b9e0272132c02d079615842b2923f0ace48ec20b809110a623f473c82650f3a24bc35a83b3011e0d9472989cd17da257a1e5c5b9064a1fea016c5b9064a158c1e7802d00422a443fe402d879e16e42b385650ac2158c2db853d082e48fc91d805d15222c3474e83cb03f200b412c8a4b12610f3e2dc83250ff6159c2b089a5247609bc47e43cb8c2e0f2a1e6c1a10296340a1e5c3cb05860b9462543cb9bfa0c6c62a43c9913e050c4b743c78c5203540a743c580fe43b20fac56503e90ece47e826f13490cbe1d9832f18360c54611432f857e0cba1e1c2cb0636386a1e0cc6b1c5a0afc18d82e51c8638447e98e24865f35f418d832e877f13cc55b43bb877631a21decd2b1a5e0b9460843bb85ca388a1dcd12f209e44447474395872a387463182cb1c150ede2ac855f1c0d0ed66a19231005631121cac3951bfe0b94626439586360e52177c3b50a2245a41b586c1036612cc0a682ee860f0c1c60f43b58a220dac7cc81b3029a255a1d9c32f183d0ec67158e19076234c21acc2f903fe0ad213dc0fb04f50c9e19383588753130426183a885930b241d98d7d058636321d9c31505c635da1d4cf5909190b266c48d79059236621d1ca1102090e860c3918e868706641a18ece873f03e430b81c4871b1604309838c873b01b45fe43979c1a387c1658c64865f36641978d78872b31641618c62813329a404c8926871b0e3419b43938a1e28f21c7c6010eca0d421c6cf2f033d0e1e02982c70f19069e79781a6870700241cc438185c6362a1accd7d06b236921bfd05909aa04121aecda31b0e0c54161835d1b710db66b88c2702d6345a195c6e11cb21f3c38c856c831f0cac0c74361983235ac0b68d0886bf3e449148950833b0674857435d9dfe36521adc3390de90c9e1ad8315064e365a1adcd7b053635e21acc2811b310d4e2959169099613bc0d489c30d0a11948ad4071876a01c21a8c3b50b4d069e1da81a6833f0ed40cf4349876a0e0a1a3c3b5070d0d161da83a0866f0ed41cf4175876a05d2199c3d313790cbe1ea89bc864f0f444de4325884226f218dc3cf13790c561e689bc8623)) (q (ReplayFast.packedGroup 6 0x8412784cd04c607e40b3841901f6292c03e802103ce093c26590070402059c2668263083202c40ff8e690a8a0c0413b803305990c061d88b0906ee2ef47e642cd927a0b3446f4167804201f40f3824f0996401c100840f02ce0ab2166c26f124d059e734868502ce0dcc5b5403380fa008401981f903ce023c12c80fb055a0f4c1a98621073509de13b82858c3e0ab213bc58b00fa00840f3824f099639a4803420d81fe436401f417f886a488a0b7c363049d00860108104826324dc130890881e7061c21c8fda8077248c13088ea804301f41568107010a103c1318387041a052401d86070c3e03cc0108d8b05ca365a010c0e518b631a46358c510b8216040bf873b0eee00842fa8c3904763ef2079c0f304c6083460f83011b1103ce131820d06220b3460e403b80fa041c13181e106c608340a48387081e021405e80e5201e05842c8816f03fa0a14003823b01e604c4000803b06220b3462b8c2f18aa184c15e403b9a8600ec1808057186d03ce03e810704c608340a481610b22403c20780e5078209dc62d8e2b1bba350c079822523b109de083807d04c60834058840f04ed0a1603e810704c608340a481610b22403c05881e106c6103c60581310782365c13bc3bb04ee089461882e51b9d09de30988fa826303940988d4300760c046308c370f06317a01dc0e51c32313c70d803b1bb504c618882cd0262315c617878318a905be0838263041a09ec142816f059a09da03ec07d064d08f637b8ee1221d01f603e823c841b07841b1837e83db0bc4103820d0e5207b21ffca4b12790d762c7816086b3051c0a18816856b0e74156819306b20dfc1568da306ba365422c845705ca0b8c6168db903fe08046e3837d056a25321acc3ff06fe0ab46d1835d1b2a116422b82e505c630b46dc89d3117616a455a898506b2257a1ffc2f1055a0a9418284b287fb36c46cd82e31b1d0f4630b8d2d058634a20dac439096500ae0da802b07a22a7c622414d86d60534387409f813e360a18acd691ada0c546b2409f9b3e0c546da400b8016027a1fdc14b034233ea1fcc1af07dd0fde0cf906d1361062613181891d1108f611e8d7b1b160b0c6cb42ef8f4e009202ec2ef00b90fd6343805c855f0abc02e405b80b60172017c02f00b90efe1df805c81d303a402e426584ca01721f9c48f00b90e4e1c9805c8233046402e41d183a20172060c0c100b90d4e1a9805c87df26dc02e40bf817e0172047c08f00b90326064805c87d31f1c02e43dda2de01721edc54f00b906a60d4805c846f08dc02e420f841e0172123c24700b906be0d7805c827b04f402e40c7818e01721eccb2300b90f5e2cb805c87ab15f402e4045808a017209dc13b00b90f4e4e1805c8787111402e43bd8cfa01721dac72300b90e261c4805c8767493402e43b1948201721d3d13b00b90e76293805c87373e0c02e4397a0d601721cad00100b90e2e7c7805c870f3d5c02e43818cc601721bccebf00b90d8e287805c86c3147c02e435189520172199c4ad00b90c16276805c85ef1a5402e42f18a220172162c69b00b90ab6295805c854b14a402e42818a420172135c4f300b9098e277805c849f45a402e423d847a36241628d78847b0b341408d76837306e46c4829b1b1906e616682f11b31060e131815981aa041209cc9b10e4e00b2020c04122b5040602e84ef0b160402084c05d020e0fc41f781a881f32d7402e40ed8cce265a06dc05d006a1424085823d1f1e011427986b2816b02d44af405f80be415a06cc9f700b902ee7be814e816f171412b40a380ae069a04dc379040d01f62c78b0c80d3062c90840379b2e0e046d2400d8efa036c026800d01f2057c0dc8671006e34d2006c0e501b6026c034800d095601ba006c0a301b601b40c1800d0cba01f2051c33f0d8a036c0848ff301ca01340518f270271028e7f9806901b601b40c184ab154e116c22c806501da0e52034c0db00da039419f804d00d20e7489882fb01b2058c1108159193a04245188c8880d30cfc0518ff3009a02ec1568ed300d201b405b806e8177036c08440a381b6039404d8ff31d6e036c0c180a301761974767824f074e01ba127c62f092502ee03680bb01db00347f8806e81b701bc08c824f00de4454891803500da039402689d304d6036c25782fd02723c9c5fe40db82be0394338838501da021406d806501a503b60768c9a84d7448c037824f009a057c11084af222a00d4135813900da03948778bfd06ca447a135c24f0ce2400401290c7025a09ac4c0424f92a60bdc037806d22464454072804d01462ff406d8a0300ca27da110c06d06c205ac110418380ba3aa416591710812013419f837b06ca0d8c1a7837d0b8e13fc34591890ad2093c2f08182849f0b2c295418381c20bb408b81830932425c15286310a02143c4e98305049617f41274305870a34e2165c69900b90ab67f986c51ec9069e0d3833685473b541fc83ae8533004475142958c1e15dc040c19f0e820d4202dc05b010109fe187850a84ef0a141de816f05ca011c62042658d2a0ab42f0820f136e0fac31541d780ca053a0e9c1070387103c0614075a0da0d1a017c0af0e9a01d40cc8107060a2a340178660810313b40408ac309520a8a0dfc1d71f660cda0b0c0110b7902b62068b38805b00740384011805a15942dc80111daa) (ReplayFast.packedGroup 6 0x22ec0bc814305f6261206ac0c107ae2692060c0a70182276c1d388fd0652035411c88bb0a1a039c4e6839d032206944e9895f10a6051491582f502361964370827f09321b5c564813a81cf03044ed80d5047222ec1d388fd2316214c7ce86d51cb227b44c28a9504c224ba06ac0c113b60e9c47e826d0ff50306053832d01aa214c1ea88bb01ce257c4c880c11399039e19680a701aa214c1ea88bb0b5a261407387fb04ce1da449740e7865a029c06a885307aa22ec2d6898514aa0ad447e89cd04c226440dc892e81ab0dbc05380d50ff606cc15a89cc81ab0d5c07340a7858a269417b89db01aa214c1ab80a70ff6039e13688fd0cde257c07389850fb21b0a053c2c5134a0d5c17b89db01aa214c337895f0366273405388fd036a22ec195813c836b0c141c3835101ce06d2053c2c505ee276c4d280d510a606cc4e6830506ae19bc4af87671cb204f445d838706a2029c0dac9d30b52261209ec8e3027a274a053c85d0d82029c59841b3934a0d5c337895f065a3dfc50e86d501a61e8407388fd04c224bc0aa82111175035617b89db058a26940d980d5139a26440f2895e81ab03540d9c2f713b60b144d2832d036622ec3fd81c5036a27320e2c2c5134a06cc45d82f713b6099c497832d0b5a26144c881b98ed2257a0daca4f0182257a0d9c2c5134a00bc3fd8e4b04da23f206ac0d5015e0abc01041ab887606d20d0c4b3004105fe6de8d0319ce337c67a862d0b0a15743b1409382fe03e201cc1a1066600b401c8263015e101c359809302be0be410581dd0745024e178805d063204140d5898b061a037404982b6834312cc23f81b9029d0536150813681bf083c1bc404f829a037a01fc03f009d054e13582c507b905360d082e5057e363203ec14d07921d7403e8a1d14ee277a0a6c14708a605144068357143a230a06fcd89060e3662031c153131a050c464401186d605340d9400f9a1a344c1718d0e8017003c06f80b10015003e031812f06ca002c10990e50b160044170827d1e4e3a440fe828f04123a7a005c33d00163ac41098297045e07cc7ad8ed080170cf406f8245036e041c00781ff001506e62038363020a001403080ac8343308c1718c1c832b0c944eb41299aa6355c1618d5481af0d441bf403f807e035a06ac3050c12100c1a1409d9aca0b0c6b3409783160e6201fc31b05863072016c07f020e064c04e8097005a00fc06a81930332068460140d58c2e307a01fc02d012e064c0ca8129018a00fc1f581fd231a3bf407f8a550c2e06e201fc193032a04a40628105005a066406a803f029d035604b833303260f7c03280d503d606e407f821d039d06e60d0865d07f6052c1cf8cf0832b078c0838195032602720cac107012200b404b8333032606e40f38969033207141d880ff10ca278c11f84e90662243c0ca8225053d07160cc819301ca19741fd8d4d038a0074678804b07be33da0dcc1b9033206820dcc10501ca185c30a81b91a860f2c6cc801d03ee0354024804b1aa9078e0828107005a025c199819301ca02740f181ed0c2e350c1e5801d01aa012c6c441ed829646240d041e383ce052c07f81e283cf041407286171a860f2c00e80d5009633ca0f1c6df121d00b60838105010a079c1f5862b0c4a0b1401f83c504ea494c17f81e304a207b4071401d803a2c54375802c83cf0ccc2dd86250306053a0dcc1711ad106b68178a1e807f455401f416f81ca0f94004409782de01fc04b810681d711341054097812e06e40d6869f1b7d025e0dc807f0666064c0758097046603241d141b983720b14107862b07d60fba0dcc07f0666041410a823305fe0b5c2dd82750c4a03540a780b1007d06b60b783b12312064c07f82650282334a0b7c19300fe03120a0c1ad034209bc16c40eb83260ccc0838097018a085411983752292057a062c107013b02bc09b4097876219741de804d01960f32041c04b071900266c78117001207f410a4009812e1aec75d800901060fac6bf89b11a91025e025801b00e20022041c11714dd00260048c2505ca366a004c0091b1d014e01c921102823f6a00cc36100d227cc0834009801202746cd4009812e03140418d7f00123b546f48b0f01d624847c58d371b7a014c37b8ee102de0d8c23a835102ca3f6c86d8d01191e374c52680190a9614f40e083af0522280a0b7c0eb124234dc0b7845902ca3402075ce41062238ca004cd7f1dfe3b74004838b242103165ee8b930aca2502041c097189631b4131858f0aca28645878eff1dba3b5415c8363001230ec600839906a20e4c2038c5f042e2fec0758a7d0106031463740978372312c04b8c690536317a04bc1e706a2436c619855308fe304c23e8dbd08ea0d8c2348a19161e3f6c5fd8ed5004630ec02986f71dc20704148809718e23edc12a41e78f2630ec26a8c0112423e2c8278c131b7a31bc1638249130a0ee449741b9857e366a0b7c3ad075614f41c1403786c20ad2019c36307110086010816f20b200cc0dc802102de4164019803682cf2ccc59e82fe81a729444d2407d86b220fa019c033050a403a019c02103f200cc0f3825901a605bc4e9403382de274c0108299031a05bc0198a5900f9034e187886b125d01f6010816f0f22034a019c27700fa00840f38167006624ba0f3c0fb055a18841e94167804207e4525407d84ee))) (q (q (ReplayFast.packedGroup 6 0xa400c8037161a150c29e80731dde3b544908edd00f2009c10281cf001e0b141ec83b3215a408412281eb004601cc00c8eef1daa0ffa007c019004601cc010837f12420a8c7778edd00ee003c1158788801f008c00c80731dba003c18a402780ee008401180290502001400c837f006e01cc03c91f908ea1374176802b05fa24840098b5b022a0be45238117006610240138eef1dba01b424c803f02aa245c11589b3241a0dc201fc013036e0084011801900e63bbc76a8edd00da1264115817d0d9a39643d08a17119d00ce0118073003200a409a82890d3d00ae0108023005200641bf8037161a150c013853d06a201cc7778edd001e04ac8da82ff058a0f642f781eb0296027a013c0191daa0084490802300e63b74014828105d2003c52a8ab722e648fc0b3874c8047003c19780192192041200cc0270046006403b81610b22403c14c800f01ca041c0948025040207fc04e82c100660b0c7e28d3f18fa36041118613005500ce013800f003201dc0118107040202740ff806d053200940b085910252403c2d080e51a8209e463f82230c260b44015c2431f85009e011801900ee05842c8900f001e041c094894b1af2362464081ff14c208f46a14023804201dc00c900f04c605842c8800f006e02840558005018201cc07d801723f2096452581ab09ba10240118d9d039224b2011c02100ee00640b080ab001e030403991f9000a00dc13180a1002e06ac26e84090b2203ec8078a4b04b20804011802b05320394013893d02160f440cd82e7092e0252013c0270586336c6708cef036a3252013cce319ea33740da8c968047008400280ab0142098c00c807702c216448078037004e008c03980fb002e47e412c81ab09ba1024525893d0c2e184c6dd402b8032003c0ff803e804f045c00c802703fe07f478d4027803201dc0b08591201e003c6a18027009e047408d8033076e070437486f10c021cac01580fd01f606f2019c00f0b9600cc6bc404f9a8602ac05880af004201dc00c900f04c605842c8800f006e20941128003006638245c48e07081213740d58235014d00ce0018d43004e045c00c807702c21644807800f006e157c01980fd0e9e1c9439686010d5e00ac0e08029040201cc1488ce9039637cc0d991b48067009c00c802100ee05842c8900f001e110409084b303821ba4300802b005201cc07d8033147638645308dde808302240814033800a0084140803708122ce2011c00f007d0066164800f809e00840078037000a062c26b8041052606ac0508016801f0084002804f00da00dc1c4818b0066098c00c84990312054400784b321b6025c0f4854100ba014c15882c50c4a04f4011813b00d2106408184db0116069432f8253040a053417680a51d2e125c09f894302f6209436686cf1cb243744614069880e3f6c0568313063a3dea011c00f00a60084002804f003204f411d803702a218942f882b10c0e00cc0c581890966025c02e81e921b63e7c05781e5167e02f40d680e5004601a42638b8f191901a607282e31916077c6e8402381ca37547238c9100460af202ec03702ae470c10f40538032001401b803302a2014c0dd83fc80a7006400280370066054400790db03d206e41fe8fdb044e243a007c037000a05440c48021009e00cc00c8351002e03cc08180530c4a07ac007808f00ba0912007c021001e017602e825c80a700841a880330032014c0aa808f00ee003a029c07701c1013e0198019009d00de0108363006e0682019c02101ae0f3c04b401980ee01a4010871306a200dc2278019011e00140a8818900663f6c0798185002e0e8c0924033853206dc065805d04b500660108161006e113c002815108ae0d442c8900f0532062401980ff07ea3eec144820d01d20c2c0298019036e080402e84910452243c067819b04d21e9a019c69f006501462458fe680530ab46d181c500660fb41f8817701f636e401481b1196d00a60e2803307e2037c0bb80fb01b636e42bd80e500a2326430c8029033105de01983ed07e236e464381771b0d037e01983ed03ae03ec06f41a3834607620ebc03307e20ccc68d839700ee22ec0a282cf13a1071601983e71b29069e0fe81488347051c1a240338066068a028c051034d016602c81d683333c3c836819e82ef186407b81da801f06640bb82c909660ad401b800508b2113c0dc840507fa06ec432800f038a25a408d8cd119960b8c66641c588b2115c17c84d10d3d003e0af8063001d06ee30a86171b3106660bb82c9096611640cc41b996022c2c1718b0482ef013c0bb800f13a6051445d41b58c2e09020d9c3051f2610247ef41a584a23ef20d1c2b5034106468e68355034505e6207810680230bc4008415393c621945e689b282870cec1d9818100c23b8a09ec1fb06063c7a09dc35b17f226d2073c69f0549035608c8f7c8173061c0dd8f930171030601f835d065d029e42885f3105102561c288b680ef029c06089a500ee214c7f9815307aa0df419f82ad06f6045c4e988bb05da12641a788c680ef03044d280a701ce0ad43fd80d500ee1b8408d86d712be2e5c4ed80950ef623f40488ad680ef03044d280d50dc21b5c739807681ab029c073839d13a6035474188ba81cf04ec07389cc827703044d28339066a276c15488fc81cf03044d2839505da029c156849901aa) (ReplayFast.packedGroup 6 0xc7c26e8361003608ac314802a803701b400785bb0002005400783e5002e158413181070812041403080110666057408985cb00060214003815f06d2006412b831f09ba0d8410d8309015e103c06380310326126409f85ef1f6a41d482582ed02a6184c6e14019820e103c00783330306053c30d8100802b003c08c8105020e0184009c00f0013103c8d94001801e000401180091842004c024804b1ab203546c540138012000400c80231842369c1cf8d7b0316041c08280850022003c072801d1a8a15cc11b80130a12001c0af8ccf04760aec00d81dd00e23cfc6ac4013804600040b480090002344400c80231842369c1cf8d7b031615cc11b8617020e04140428011044207bc0d382a700ca065c82b81cf01c6454c03140098046000400780e50012004c0b682211a2a00540a48d0d03fa012c00e8d04802b0024011801302da006468a839f1a16185c0838105010a0044007806507c2038c689823b0a9a009c7be90151a0e15d41c786bc8027008c0838001001205a401a8019020a0214008800f184a302430b801300ca038c00a810d023201940088197202a3b244fe80628027008c00080091812011c60c8019184a185c0838105010a091c1568011001e03940a48c1d07e607f402a846d182a0e34112825f0c3e40240d280e100c6241c59e8ab28013008c000803300260022019c00107f1004e01180010026019c08381050a1229bc0198173182e004402880250b0e006430b800f01ca0f84611854d010100ce0118105020e021400880070002019c0308509003206bc00780e51532300c662839f0092332400e818b198615cc11b815f0066069c52e915305f2073a00cc023020e04140008d97183e05b40b98d0f0a123332000c001003200be03b89d6803306ec1184001801e03941f883e507d6005c00c8001005a0e7c6dd80831b1d00b600b800f01ca35dc0418d808003005c00780e5184a307460d8c270c160e342ab8175000201d200cc00f07e20414083808507ca005c1f5801101ca069400c8c25183a306c60b85570c2e067c1fb873d0e76305475d8601068e0d2408f8c030a1207f460487431831006600783f1020a041c0428011034a0f9400b83eb06660394016839f1aee354c0258617033e1cec30080191f8a1e5c685402d801e0fc4083810507d60f940728d7f1aba363c0b7801f00ae334c03885090d72006468a402b8022082c04d82ed05f2018c0a9401180560044007811902aa19c401b802d13020094134812c805b003c08c802b002219c40128039005a0ed417b81550056004401b8357001e0464017821901da13ac01e80911e020bcc01d403d83e2003a01cc18d001e02c42f2819c805b00dc007811902aa00b409880b102124032016c3b5006e0634007811902aa1874016876b026100de00781190056004433882ef001e046401580110ce20f5c065825a8057003c03d87568027041413d8106801300240ea800f01b205240fa828702c5002601b8077001e075406c814903ea0a1c00b801313ae07f40158617001100de0bc81d48013052407280091b7a33d467f8a5719bd004e0c680370026041201bc263001e01141d1803102bd004e0a481d50aca003c06c829d00ee063400b8013006e05240ea800f0b32036403b80130722063416f82dd040600e41b1900920ea0e6c69d8a111d4a13448c6403985ba0b7c2b282e1053a018405c800f0722098c1ed818909ba0a1c53180e3080240247d08ea504ae0acc8c64037801e16641708061017201dc0af8a7f01a60d8c20280a90c2e275a009c0610172003c06c829d04c605240ea85650b320b840c682db23a20ab40af8f7106c62a3c2028012805706340a481d50aca00ac01b82db02be3e5411b40138802004a01bc105005600f417d802b020a00f416982d505f20aec0a481d50aca003c2d982e10b7607f401b806100ce005c01c803f02ba28440c3823b049a0c8c47a85fb0b7e0e6c07f834d13ae036430b90e1028205fa01fc3630752078201ec15f1ee2044c07c4039805604140ea8037001e05242dd85b300ce159417c82d50072284475282570612086c156869f2126021c0a08c028073005c1b180f907860f6c05f89d70d3e184c07f8141180d00ce0ae8263074100ae082802b03aa00cc80f8163006f00f469d836307b6024a019c1d5019a2c940b1402b983a305c00b800f01ca162405140298b12015c0df40278232003a00bc017183e008e03f800e802f3624007806d0046009c0c98107002e00a40a7840f007100a60fb81fd1aae1624025800f01ca48c403886b91e320cda00bc0171a1d009e00b8d0f004601b40a48d89004e003c1318387008a057a013c06705760b6c01381fd2461009e07280211bba26e46f240218096003c07280208047005c687806d020a041c2848efc802f005c0b58d68804343ac7e2401780da005c918801b034e01b40078193199a0a9c062401782da365c0368017020d006678c86010b12068a00bc1651b123334007804b01ca01c435d8ee1002e00b4207840b1af204e46a14017801e0a4415582a71a8624540e0855f0aba38dc1f58e0a8027294c34f400f804600a40028021050201cc03c8019006e0dfc23a91f909ba003c00b808d0081003e0108023005200641bf83511242004c00780ff16a61a7c05883b3025e06da007c0210046)) (q (ReplayFast.packedGroup 5 0x1c139802e8013000c127400780021fea001c36313a600043fd8007028a000a003c5a9130a00041b182f1001210dc5fe8001000e0d8c178843714b214d47f9835f1e0d00260048d0f1812000417880f701e231dc8168c9a80130024005800705f60882005c00100da0d8c178843717f900260008363000e01bc006806d05e20d840c98737026e00240b8853505f604cc1af843701e90026000836305e2333465f80ef086e324a003c07700021fec55289a480070bc445d400180020024003823b004e000c008800f01ca01fc0828c1f184e308c49f8c1d071a00a402a8c171f563022000c0270002003c009807f11ea002a004c0010b420024011800b820e103c0a74009804e000c009800b183e29c4004401380be0562005c5a10002003c00583df07c6074a005c003001e03940048c271836154414a4009800e009c7be8259001e0f9c07d81a8800f003c03f80030002003c0728105020e307c0038065008630741c68c270fd2103c02c40078022041459081068007003c08c8077003601b4082800301a20054003893f1a42002400d806d020a24fc000800301a21fa4083840f005a007c00a80071b22345c6af8021028e274a004c0170022003c072824b071a3432001c01b00da000400a8007020e003c0018009020a0044083808501c60064007819306d2095c18b82eb0b1a19b40578f9315fe0e92001c00100da006c083800f081e000c2dd801b00da041449f8017000e040412e861306d9000e000801b00da041400a8011020e0214071800b0ce2000a005c561002203240e8828d00160d9475380b70641000e17680250002001c00d801300da04140088107010a038c00a840901220bfc1df81fd00061e9c10c8357024e063a001c561001e16cc17085cb00060d8414084dd1f26003c2d985bb0ac2043c21e844d0b461e3c2e18c7304ad004e0368013020d006e03681070002070c00a800700da041c0828085000200440078333081e01640a780e31d92006c1b482eb062e073200dc06d020a004408380850002103c02c80e3001e0ccc0a781831d92009480a85430a8a08ac0c98015017a172c12e8207013603ac1e381d1045a0efc17682f70f4e01f409d81911175005603681070002003c00a801b0666103c05d401b820e003c0a480c3157e3df42b58236802b001c00a81f704410056000806d020e04140428011034a001c00780e5081e0f940fb8017005a0db400f88d71a1a05ac6b3400780da041c0828085000200440078007002a0ccc0af81dd00da04140308011001e000400a833302ba044c0838085000e057c1b480310326126420485cb0006098c057801904ae) (ReplayFast.packedGroup 3 0x60004005802f000a228c1ec800c800b001c002802f001626941658341164e44944974005805e0034000c001000a01dc0038003013202cc572815b0696084c0358111038e2d7a002c00f0003001c1f48001009a00bc4ed8853157a14d447e400187d20ecc0268001000a0022000c00300ee001c000838100b606540378c1e801304dc32e895f0516335409180b4800b002406e800505fa04640a14009800600040c083670766098c8568b1110c22bf41418008801f000c03b826301cd0036003800d1c9609c447e400d801a276c4298007157a23f2006c00b134a001c4ed8853117628bc593892e8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27250 : (runProg 6 (evenMask 217) (s27250,get4 s27250 0) p27250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h16 h24 h39 h60 h64 h76 h80 h84 h88 h102 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4886 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1035 84),Z5976,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6743,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7739,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z5239 u39 39) u103 103),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1278 u17 17),Z6142,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2225,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2225,Z2225⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5490,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1473 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z7278,Z2382,Z2382⟩,Z3545⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5681 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,(R Z6532 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z6020,Z1105,Z1105⟩,⟨Z2049,(R (R Z6786 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2877,Z7776,Z2877,Z2877⟩⟩,⟨⟨(R u102 Z277 102),Z5264,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1336,Z6184,Z1336,Z1336⟩,⟨(R u12 Z2251 12),(R (R Z7071 u16 16) u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u12 Z475 12),Z5528,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1498 93),Z6350,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2473,Z7323,Z2473,Z2473⟩,Z3619⟩,⟨⟨Z724,(R (R Z5726 u39 39) u103 103),Z724,Z724⟩,⟨(R Z1789 u33 33),(R Z6570 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2628,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2628,Z2628⟩,Z3880⟩⟩,⟨⟨⟨Z87,(R (R Z5135 u60 60) u124 124),Z87,Z87⟩,⟨(R u24 Z1154 24),Z6062,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨Z2964,Z7818,Z2964,Z2964⟩⟩,⟨⟨Z308,Z5294,Z308,Z308⟩,⟨Z1369,Z6224,Z1369,Z1369⟩,⟨(R u109 Z2313 109),(R Z7180 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R u12 Z513 12),Z5592,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1530 93),Z6410,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3694⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5771 u60 60) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1824,(R Z6612 u104 104),Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5183,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),Z6102,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2183,(R Z6859 u104 104),Z2183,Z2183⟩,Z2997⟩,⟨⟨(R Z351 u103 103),Z5429,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1407,Z6270,Z1407,Z1407⟩,⟨(R u45 Z2330 45),Z7217,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨(R Z562 u76 76),(R (R Z5630 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6444,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2549 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3771⟩,⟨⟨(R u84 Z969 84),(R (R Z5844 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1847,Z6660,Z1847,Z1847⟩,⟨(R u102 Z2774 102),(R Z7608 u104 104),(R u102 Z2774 102),(R u102 Z2774 102)⟩,(R (R Z4823 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4901 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1039 84),Z5988,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u102 Z1960 102),(R (R Z6764 u16 16) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2841,(R Z7744 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z227 65),Z5245,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z6154,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2234,(R Z6951 u104 104),Z2234,Z2234⟩,Z3206⟩,⟨⟨(R u1 Z408 1),(R (R Z5496 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7296 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5690 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u33 33),(R Z6540 u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2591 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5107 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z6030,Z1114,Z1114⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6790 u16 16) u80 80),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7797 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z285,Z5270,Z285,Z285⟩,⟨Z1348,Z6196,Z1348,Z1348⟩,⟨Z2269,(R (R Z7079 u16 16) u80 80),Z2269,Z2269⟩,Z3317⟩,⟨⟨Z495,(R (R Z5543 u39 39) u103 103),Z495,Z495⟩,⟨(R u29 Z1502 29),Z6366,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7357,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3635⟩,⟨⟨(R Z748 u16 16),Z5732,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1811,Z6578,Z1811,Z1811⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7470 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5150,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R Z6070 u104 104),Z1167,Z1167⟩,⟨Z2159,Z6842,Z2159,Z2159⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z325 u39 39),Z5299,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1381,Z6238,Z1381,Z1381⟩,⟨(R u109 Z2317 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3382⟩,⟨⟨Z524,(R (R Z5600 u39 39) u103 103),Z524,Z524⟩,⟨(R u93 Z1534 93),(R Z6418 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7406 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3719⟩,⟨⟨(R u84 Z923 84),(R (R Z5817 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1828,(R Z6622 u104 104),Z1828,Z1828⟩,⟨Z2731,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2731,Z2731⟩,(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5190 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1210 24),(R (R Z6112 u16 16) u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2189,Z6864,Z2189,Z2189⟩,(R Z3023 u60 60)⟩,⟨⟨(R u24 Z356 24),(R (R Z5446 u39 39) u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1411,Z6280,Z1411,Z1411⟩,⟨(R u45 Z2336 45),(R Z7240 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩,⟨⟨(R u12 Z569 12),(R (R Z5647 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),Z6498,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3795⟩,⟨⟨Z979,(R (R Z5860 u60 60) u124 124),Z979,Z979⟩,⟨Z1854,Z6676,Z1854,Z1854⟩,⟨Z2778,Z7618,Z2778,Z2778⟩,Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5063,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R Z5998 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1970 102),Z6772,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u24 Z2847 24),Z7750,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z247,Z5252,Z247,Z247⟩,⟨Z1307,Z6164,Z1307,Z1307⟩,⟨Z2238,Z7024,Z2238,Z2238⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z5504,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3578⟩,⟨⟨(R Z694 u16 16),Z5696,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u102 Z1751 102),Z6548,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2605 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5117,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),(R (R Z6042 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z6799,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R Z7801 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z5274 u60 60) u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1355,(R Z6204 u104 104),Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7099 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3331⟩,⟨⟨Z505,(R (R Z5564 u39 39) u103 103),Z505,Z505⟩,⟨(R u29 Z1506 29),Z6380,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),(R Z7372 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3644⟩,⟨⟨(R Z772 u80 80),(R (R Z5744 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1815 u97 97),Z6588,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u84 Z2661 84),(R (R Z7474 u16 16) u80 80),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z4761⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5168 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z6078,Z1193,Z1193⟩,⟨Z2166,Z6849,Z2166,Z2166⟩,Z2989⟩,⟨⟨Z332,Z5308,Z332,Z332⟩,⟨Z1386,Z6252,Z1386,Z1386⟩,⟨(R u109 Z2321 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩,⟨⟨Z554,Z5610,Z554,Z554⟩,⟨(R u29 Z1554 29),Z6426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩,⟨⟨Z936,(R (R Z5824 u39 39) u103 103),Z936,Z936⟩,⟨Z1832,Z6632,Z1832,Z1832⟩,⟨(R Z2755 u38 38),Z7536,(R Z2755 u38 38),(R Z2755 u38 38)⟩,(R (R Z4810 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5215,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1217 24),Z6120,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2209,Z6875,Z2209,Z2209⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u24 Z363 24),Z5462,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u12 Z1416 12),(R (R Z6294 u16 16) u80 80),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2358 109),Z7254,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨(R u12 Z579 12),(R (R Z5660 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6506,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3811⟩,⟨⟨(R u84 Z1018 84),(R (R Z5869 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1864,Z6694,Z1864,Z1864⟩,⟨Z2787,(R Z7705 u104 104),Z2787,Z2787⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5069,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z6012,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6782 u16 16) u80 80),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u24 Z2859 24),(R Z7771 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z272 u38 38),Z5256,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1327,(R (R Z6176 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2242,(R Z7052 u64 64),Z2242,Z2242⟩,Z3306⟩,⟨⟨(R u12 Z460 12),Z5522,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1494 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R Z719 u80 80),(R (R Z5709 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1762 u97 97),Z6558,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2615 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5127,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),Z6050,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z6811,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,(R Z7806 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z5288 u39 39) u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1359,Z6212,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R Z7145 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩,⟨⟨(R Z509 u76 76),Z5577,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1510 29),Z6392,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2499 49),(R Z7394 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3665⟩,⟨⟨Z883,(R (R Z5763 u39 39) u103 103),Z883,Z883⟩,⟨Z1820,(R Z6602 u104 104),Z1820,Z1820⟩,⟨(R u84 Z2670 84),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z4769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5175 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),Z6090,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2177,Z6853,Z2177,Z2177⟩,(R Z2993 u124 124)⟩,⟨⟨Z347,(R (R Z5423 u39 39) u103 103),Z347,Z347⟩,⟨Z1395,Z6260,Z1395,Z1395⟩,⟨(R u109 Z2325 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3454⟩,⟨⟨Z558,(R (R Z5625 u39 39) u103 103),Z558,Z558⟩,⟨(R u29 Z1565 29),Z6436,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5833 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1836,Z6644,Z1836,Z1836⟩,⟨Z2769,(R Z7589 u104 104),Z2769,Z2769⟩,(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5227 u39 39) u103 103),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 (R Z1226 u20 20) 24),Z6134,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2221,(R (R Z6932 u16 16) u80 80),Z2221,Z2221⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u24 Z372 24),(R (R Z5481 u39 39) u103 103),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u84 Z1441 84),(R (R Z6306 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2362 109),(R Z7267 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3501⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5667,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1654 u88 88),Z6518,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2577 49),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3820⟩,⟨⟨(R u84 Z1025 84),Z5962,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1868,(R (R Z6716 u16 16) u80 80),Z1868,Z1868⟩,⟨Z2820,Z7713,Z2820,Z2820⟩,(R (R Z4879 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4891 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5978,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7741 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),Z5240,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z6146,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,(R (R Z6941 u16 16) u80 80),Z2230,Z2230⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5491 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6316 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2383 45),Z7284,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3546⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5683 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6534,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u49 Z2588 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5094 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1107 24),Z6022,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2050,(R (R Z6787 u16 16) u80 80),Z2050,Z2050⟩,⟨(R Z2888 u88 88),Z7777,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z5265 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1343,Z6190,Z1343,Z1343⟩,⟨(R u12 Z2255 12),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3314 u127 127)⟩,⟨⟨Z478,(R (R Z5529 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1499 93),Z6358,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2482 u104 104),Z7344,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3620⟩,⟨⟨(R Z745 u16 16),(R (R Z5728 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6572 u104 104),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2649 u60 60),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3881⟩⟩,⟨⟨⟨Z88,Z5141,Z88,Z88⟩,⟨(R u24 Z1155 24),Z6064,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2150,Z6834,Z2150,Z2150⟩,⟨Z2965,Z7819,Z2965,Z2965⟩⟩,⟨⟨Z314,(R (R Z5295 u60 60) u124 124),Z314,Z314⟩,⟨Z1370,Z6228,Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3372⟩,⟨⟨(R u12 Z518 12),Z5594,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1531 93),Z6412,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3703⟩,⟨⟨(R Z908 u17 17),(R (R Z5776 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1825,(R Z6614 u104 104),Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5184 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1204 24),Z6106,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2184,(R Z6860 u104 104),Z2184,Z2184⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z352 u103 103),Z5439,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,Z6272,Z1408,Z1408⟩,⟨(R u45 Z2332 45),Z7218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨(R Z563 u76 76),(R (R Z5635 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),(R Z6446 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3774⟩,⟨⟨(R u84 Z970 84),(R (R Z5847 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1848,Z6664,Z1848,Z1848⟩,⟨Z2775,(R Z7609 u104 104),Z2775,Z2775⟩,(R (R Z4835 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5060,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5990,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u102 Z1967 102),Z6766,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2843,(R Z7745 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),Z5247,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),Z6156,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z7006,Z2235,Z2235⟩,Z3207⟩,⟨⟨(R u65 Z434 65),Z5499,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R (R Z7297 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3566⟩,⟨⟨Z688,Z5693,Z688,Z688⟩,⟨(R (R Z1737 u33 33) u38 38),Z6542,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2602 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5112 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z6034,Z1131,Z1131⟩,⟨(R (R Z2054 u38 38) u39 39),(R (R Z6791 u16 16) u80 80),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7798 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z286 102),Z5271,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1349,Z6198,Z1349,Z1349⟩,⟨Z2270,(R (R Z7080 u16 16) u80 80),Z2270,Z2270⟩,Z3319⟩,⟨⟨Z502,(R (R Z5560 u39 39) u103 103),Z502,Z502⟩,⟨(R u29 Z1503 29),Z6368,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7363,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3639⟩,⟨⟨Z767,(R (R Z5735 u60 60) u124 124),Z767,Z767⟩,⟨(R (R Z1812 u97 97) u103 103),Z6580,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7471 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5154 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,(R Z6072 u104 104),Z1186,Z1186⟩,⟨Z2160,Z6843,Z2160,Z2160⟩,Z2978⟩,⟨⟨Z328,(R (R Z5300 u60 60) u124 124),Z328,Z328⟩,⟨Z1383,Z6240,Z1383,Z1383⟩,⟨(R u109 Z2318 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3385⟩,⟨⟨Z531,Z5601,Z531,Z531⟩,⟨(R u93 Z1535 93),(R Z6420 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,(R (R Z7407 u16 16) u80 80),Z2522,Z2522⟩,Z3722⟩,⟨⟨(R u84 Z924 84),(R (R Z5819 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1829,(R Z6624 u104 104),Z1829,Z1829⟩,⟨Z2734,Z7513,Z2734,Z2734⟩,Z4806⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1211 24),Z6114,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2197,Z6865,Z2197,Z2197⟩,Z3045⟩,⟨⟨Z357,(R (R Z5451 u60 60) u124 124),Z357,Z357⟩,⟨Z1412,Z6282,Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z7243,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3489⟩,⟨⟨(R u12 Z573 12),(R (R Z5650 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1591 93),Z6500,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3799⟩,⟨⟨Z980,(R (R Z5863 u60 60) u124 124),Z980,Z980⟩,⟨Z1858,Z6680,Z1858,Z1858⟩,⟨(R u102 Z2779 102),(R Z7689 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩,(R (R Z4856 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5065 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z6000 u104 104),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6774,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u24 Z2850 24),Z7757,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z255,Z5253,Z255,Z255⟩,⟨Z1321,Z6170,Z1321,Z1321⟩,⟨Z2239,(R (R Z7038 u16 16) u80 80),Z2239,Z2239⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5506 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3589⟩,⟨⟨(R Z695 u16 16),(R (R Z5699 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1753,Z6552,Z1753,Z1753⟩,⟨(R u113 Z2612 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5119 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),(R (R Z6044 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2107 u33 33),Z6801,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2928 113),(R Z7803 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z290,Z5275,Z290,Z290⟩,⟨Z1356,Z6206,Z1356,Z1356⟩,⟨(R (R Z2292 u76 76) u124 124),Z7100,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3333⟩,⟨⟨(R Z506 u76 76),Z5568,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1507 29),Z6384,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),(R Z7374 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3645⟩,⟨⟨(R Z773 u80 80),(R (R Z5747 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6592,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u84 Z2664 84),(R (R Z7475 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z4764⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1194,Z6080,Z1194,Z1194⟩,⟨Z2171,Z6850,Z2171,Z2171⟩,Z2990⟩,⟨⟨Z334,(R (R Z5310 u60 60) u124 124),Z334,Z334⟩,⟨Z1389,Z6254,Z1389,Z1389⟩,⟨(R u109 Z2322 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3437⟩,⟨⟨Z555,Z5611,Z555,Z555⟩,⟨(R u29 Z1555 29),Z6428,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1833,Z6636,Z1833,Z1833⟩,⟨(R Z2757 u38 38),Z7552,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z4814⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5218,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1221 24),Z6126,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2212,(R (R Z6886 u16 16) u80 80),Z2212,Z2212⟩,(R Z3049 u124 124)⟩,⟨⟨(R u24 Z365 24),(R (R Z5465 u39 39) u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u12 Z1419 12),(R (R Z6296 u16 16) u80 80),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2359 109),(R Z7257 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩,⟨⟨(R u12 Z580 12),Z5661,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1639,Z6508,Z1639,Z1639⟩,⟨(R u113 Z2558 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3813⟩,⟨⟨(R u84 Z1019 84),Z5954,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1865 u104 104),Z6696,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2796 63),(R Z7707 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5070 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z6014,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6783 u16 16) u80 80),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2867,(R Z7772 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z5260 u39 39) u103 103),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1328,Z6178,Z1328,Z1328⟩,⟨Z2243,(R (R Z7053 u16 16) u80 80),Z2243,Z2243⟩,Z3310⟩,⟨⟨(R u12 Z471 12),(R (R Z5524 u39 39) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1495 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3615⟩,⟨⟨(R Z720 u80 80),Z5712,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,Z6560,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5128,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z6052,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z6813,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R Z7808 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z294,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),Z294,Z294⟩,⟨Z1360,Z6216,Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R Z7147 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3352⟩,⟨⟨Z510,(R (R Z5578 u60 60) u124 124),Z510,Z510⟩,⟨(R u93 Z1527 93),Z6394,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7398 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3689⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5764 u39 39) u103 103),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1821,(R Z6604 u104 104),Z1821,Z1821⟩,⟨(R u84 Z2673 84),(R (R Z7479 u16 16) u80 80),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z4770⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5176,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),Z6092,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,(R Z6856 u104 104),Z2178,Z2178⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z348 u103 103),Z5426,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1396,(R Z6262 u104 104),Z1396,Z1396⟩,⟨(R u109 Z2326 109),Z7205,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456⟩,⟨⟨(R Z559 u76 76),(R (R Z5626 u39 39) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6438,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩,⟨⟨(R Z962 u17 17),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1837,Z6648,Z1837,Z1837⟩,⟨(R u102 Z2770 102),(R Z7597 u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4820⟩⟩,⟨⟨⟨Z180,Z5229,Z180,Z180⟩,⟨(R u24 (R Z1227 u20 20) 24),Z6136,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2222,(R (R Z6935 u16 16) u80 80),Z2222,Z2222⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z380,(R (R Z5484 u39 39) u103 103),Z380,Z380⟩,⟨(R u84 Z1444 84),(R (R Z6308 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7269 u104 104),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3503⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5668,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6520,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3821⟩,⟨⟨(R u84 Z1029 84),(R (R Z5970 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1869 u104 104),Z6726,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7733 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4894,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5980,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u102 Z1956 102),(R Z6756 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7742 u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z221 65),Z5243,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z6148,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R (R Z6944 u16 16) u80 80),Z2231,Z2231⟩,Z3195⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5492,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7293 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3547⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1734 u33 33) u38 38),Z6536,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u49 Z2589 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5099 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1108 24),Z6024,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z6788 u16 16) u80 80),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7778,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z283 102),Z5266,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1345,Z6192,Z1345,Z1345⟩,⟨(R u12 Z2257 12),(R (R Z7075 u16 16) u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z491,Z5538,Z491,Z491⟩,⟨Z1500,Z6360,Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7345 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3632⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1799,Z6574,Z1799,Z1799⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7468 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5145 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),Z6066,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2151,(R Z6840 u104 104),Z2151,Z2151⟩,⟨(R Z2969 u60 60),Z7833,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z321,Z5296,Z321,Z321⟩,⟨Z1376,(R (R Z6234 u16 16) u80 80),Z1376,Z1376⟩,⟨(R u109 Z2315 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373⟩,⟨⟨(R u12 Z519 12),(R (R Z5595 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1532 93),Z6414,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨(R u84 Z920 84),(R (R Z5780 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1826,(R Z6616 u104 104),Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5187 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1205 24),Z6108,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2185,(R Z6861 u104 104),Z2185,Z2185⟩,Z2999⟩,⟨⟨Z353,(R (R Z5440 u60 60) u124 124),Z353,Z353⟩,⟨Z1409,Z6276,Z1409,Z1409⟩,⟨(R u45 Z2333 45),(R Z7219 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩,⟨⟨(R u12 Z567 12),Z5641,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),Z6494,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3793⟩,⟨⟨(R u84 Z971 84),(R (R Z5854 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1852,Z6666,Z1852,Z1852⟩,⟨(R u102 Z2776 102),(R Z7610 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩,(R (R Z4841 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5061,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5994,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u102 Z1968 102),Z6770,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u24 Z2844 24),(R Z7746 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z233 65),Z5248,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),Z6158,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,(R Z7013 u104 104),Z2236,Z2236⟩,Z3208⟩,⟨⟨(R u65 Z440 65),(R (R Z5500 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7298 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3574⟩,⟨⟨Z689,Z5694,Z689,Z689⟩,⟨(R u102 Z1749 102),Z6544,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2603 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z6036,Z1140,Z1140⟩,⟨(R Z2055 u39 39),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u49 Z2895 49),(R Z7799 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z287,Z5272,Z287,Z287⟩,⟨Z1353,Z6200,Z1353,Z1353⟩,⟨Z2273,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2273,Z2273⟩,Z3320⟩,⟨⟨Z503,(R (R Z5562 u39 39) u103 103),Z503,Z503⟩,⟨(R u29 Z1504 29),Z6376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7365,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3641⟩,⟨⟨Z768,Z5736,Z768,Z768⟩,⟨(R (R Z1813 u97 97) u103 103),Z6584,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7472 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z4758⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5155,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z6074,Z1190,Z1190⟩,⟨Z2162,Z6845,Z2162,Z2162⟩,Z2979⟩,⟨⟨Z329,Z5301,Z329,Z329⟩,⟨Z1384,Z6242,Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3432⟩,⟨⟨Z550,(R (R Z5605 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1536 93),Z6422,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2523 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩,⟨⟨Z927,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z927,Z927⟩,⟨Z1830,(R (R Z6628 u64 64) u104 104),Z1830,Z1830⟩,⟨Z2743,Z7516,Z2743,Z2743⟩,Z4808⟩⟩,⟨⟨⟨Z141,Z5211,Z141,Z141⟩,⟨(R u24 Z1215 24),Z6116,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2198,Z6869,Z2198,Z2198⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u24 Z359 24),Z5460,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1413,Z6284,Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R Z7249 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3491⟩,⟨⟨(R u12 Z574 12),Z5656,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1593 93),(R Z6502 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3800⟩,⟨⟨(R Z988 u81 81),Z5864,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1859,Z6690,Z1859,Z1859⟩,⟨(R u102 Z2780 102),(R Z7697 u104 104),(R u102 Z2780 102),(R u102 Z2780 102)⟩,(R (R Z4860 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5066,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1076 93),Z6006,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6779 u16 16) u80 80),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u24 Z2853 24),(R Z7769 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z261,Z5254,Z261,Z261⟩,⟨Z1322,Z6172,Z1322,Z1322⟩,⟨Z2240,Z7043,Z2240,Z2240⟩,Z3304⟩,⟨⟨Z455,(R (R Z5518 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1492 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R (R Z7302 u16 16) u80 80),Z2435,Z2435⟩,Z3596⟩,⟨⟨Z696,(R (R Z5702 u60 60) u124 124),Z696,Z696⟩,⟨(R u102 Z1755 102),Z6554,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2613 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5124 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),Z6046,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2110 109),Z6809,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R Z7804 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z5285 u39 39) u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1357,Z6208,Z1357,Z1357⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7129 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3337⟩,⟨⟨(R Z507 u76 76),Z5570,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1508 29),Z6386,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),(R Z7375 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3649⟩,⟨⟨(R Z774 u80 80),(R (R Z5750 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,Z6594,Z1818,Z1818⟩,⟨Z2666,(R (R Z7476 u16 16) u80 80),Z2666,Z2666⟩,(R (R Z4765 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5170 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),Z6086,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2175,Z6851,Z2175,Z2175⟩,Z2991⟩,⟨⟨Z340,Z5420,Z340,Z340⟩,⟨Z1392,Z6256,Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩,⟨⟨Z556,Z5612,Z556,Z556⟩,⟨(R u29 Z1556 29),Z6432,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3760⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1834,Z6638,Z1834,Z1834⟩,⟨(R u102 Z2763 102),Z7554,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z4815⟩⟩,⟨⟨⟨Z174,(R (R Z5219 u60 60) u124 124),Z174,Z174⟩,⟨(R u24 (R Z1223 u20 20) 24),Z6130,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2217,(R (R Z6902 u16 16) u80 80),Z2217,Z2217⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z366,Z5466,Z366,Z366⟩,⟨(R u12 Z1425 12),(R (R Z6298 u16 16) u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7260,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3498⟩,⟨⟨(R u12 Z581 12),(R (R Z5664 u39 39) u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1645,Z6512,Z1645,Z1645⟩,⟨Z2575,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3816⟩,⟨⟨(R u84 Z1023 84),Z5956,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1866 u104 104),(R Z6700 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2810 u39 39),(R Z7708 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R (R Z4865 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5071,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u81 81),Z6016,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2047,(R (R Z6784 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2868,(R Z7773 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z275,Z5261,Z275,Z275⟩,⟨Z1330,Z6180,Z1330,Z1330⟩,⟨(R u12 Z2246 12),(R (R Z7068 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u12 Z472 12),Z5526,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1496 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7311,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3616⟩,⟨⟨(R Z721 u80 80),(R (R Z5714 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6562,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2617 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5130 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1149 24),Z6058,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2128 109),Z6830,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2952,(R Z7809 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z300,(R (R Z5290 u39 39) u103 103),Z300,Z300⟩,⟨Z1362,Z6218,Z1362,Z1362⟩,⟨(R u45 Z2302 45),Z7154,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3353⟩,⟨⟨(R Z511 u76 76),(R (R Z5581 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1528 93),Z6396,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3690⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1822,(R Z6606 u104 104),Z1822,Z1822⟩,⟨(R Z2675 u124 124),(R (R Z7481 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5179,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),Z6094,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2180,(R Z6857 u104 104),Z2180,Z2180⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z349 u103 103),Z5427,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1405,Z6266,Z1405,Z1405⟩,⟨(R u109 Z2328 109),Z7206,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458⟩,⟨⟨(R Z560 u76 76),(R (R Z5628 u39 39) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),Z6440,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3767⟩,⟨⟨(R u84 Z967 84),(R (R Z5840 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1838,Z6656,Z1838,Z1838⟩,⟨(R u102 Z2772 102),(R Z7605 u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z4821⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5232 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,(R Z6138 u104 104),Z1254,Z1254⟩,⟨Z2223,(R (R Z6936 u16 16) u80 80),Z2223,Z2223⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u84 Z1450 84),(R (R Z6310 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7270 u104 104),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3505⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5669 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6524,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3823⟩,⟨⟨(R u84 Z1030 84),(R (R Z5972 u16 16) u80 80),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1870 u104 104),(R (R Z6733 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2835 u127 127),Z7736,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z4881 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4895 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5986,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u102 Z1957 102),Z6760,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2840,(R Z7743 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5244 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),Z6152,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2233,Z2233⟩,Z3205⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5495,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1485 93),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5685 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6538 u104 104),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2590 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5100,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),(R Z6026 u64 64),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z6789 u16 16) u80 80),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7785,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z284,(R (R Z5269 u39 39) u103 103),Z284,Z284⟩,⟨Z1347,Z6194,Z1347,Z1347⟩,⟨(R u12 Z2260 12),(R (R Z7078 u16 16) u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3316 u124 124)⟩,⟨⟨Z492,(R (R Z5539 u60 60) u124 124),Z492,Z492⟩,⟨(R u29 Z1501 29),Z6362,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2484 u80 80),(R Z7354 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3633⟩,⟨⟨(R Z747 u16 16),(R (R Z5730 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1800,Z6576,Z1800,Z1800⟩,⟨(R Z2651 u20 20),(R (R Z7469 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5146,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1164,Z6068,Z1164,Z1164⟩,⟨Z2156,Z6841,Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z7834,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),Z5298,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1380,(R (R Z6236 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375⟩,⟨⟨(R u12 Z522 12),Z5596,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1533 93),Z6416,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩,⟨⟨(R u84 Z921 84),(R (R Z5783 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1827,(R Z6620 u104 104),Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4803⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5188,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1209 24),(R (R Z6110 u16 16) u80 80),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2187,Z6863,Z2187,Z2187⟩,(R u63 Z3018 63)⟩,⟨⟨Z354,Z5443,Z354,Z354⟩,⟨Z1410,Z6278,Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z7222,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R u12 Z568 12),(R (R Z5644 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1582 93),Z6496,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3794⟩,⟨⟨(R u84 Z972 84),(R (R Z5857 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1853,Z6668,Z1853,Z1853⟩,⟨(R u102 Z2777 102),Z7614,(R u102 Z2777 102),(R u102 Z2777 102)⟩,(R (R Z4846 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5996,Z1042,Z1042⟩,⟨(R u102 Z1969 102),(R Z6771 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2846,Z7748,Z2846,Z2846⟩⟩,⟨⟨Z244,(R (R Z5250 u39 39) u103 103),Z244,Z244⟩,⟨(R Z1304 u81 81),Z6162,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2237,Z7022,Z2237,Z2237⟩,Z3209⟩,⟨⟨(R u65 Z441 65),(R (R Z5503 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3575⟩,⟨⟨(R Z692 u16 16),(R (R Z5695 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u102 Z1750 102),Z6546,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2604 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z6038,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2056 u38 38),Z6797,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2921 113),(R Z7800 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u102 Z288 102),Z5273,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1354,(R Z6202 u104 104),Z1354,Z1354⟩,⟨Z2279,Z7084,Z2279,Z2279⟩,Z3328⟩,⟨⟨Z504,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z504,Z504⟩,⟨(R u29 Z1505 29),Z6378,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R Z7370 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3642⟩,⟨⟨(R Z771 u80 80),(R (R Z5740 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6586,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2660,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2660,Z2660⟩,(R (R Z4760 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5165 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1191,Z6076,Z1191,Z1191⟩,⟨Z2164,(R Z6848 u104 104),Z2164,Z2164⟩,Z2982⟩,⟨⟨Z331,(R (R Z5307 u60 60) u124 124),Z331,Z331⟩,⟨Z1385,Z6244,Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩,⟨⟨Z551,(R (R Z5609 u39 39) u103 103),Z551,Z551⟩,⟨Z1553,Z6424,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩,⟨⟨(R Z934 u81 81),(R (R Z5821 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1831,Z6630,Z1831,Z1831⟩,⟨Z2749,Z7532,Z2749,Z2749⟩,Z4809⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5212,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 Z1216 24),Z6118,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,Z6874,Z2199,Z2199⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z360,(R (R Z5461 u60 60) u124 124),Z360,Z360⟩,⟨Z1414,Z6288,Z1414,Z1414⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7252,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3493⟩,⟨⟨(R u12 Z575 12),Z5657,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1606,(R Z6504 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3810⟩,⟨⟨(R u84 Z1017 84),(R (R Z5866 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1860,Z6692,Z1860,Z1860⟩,⟨Z2782,Z7698,Z2782,Z2782⟩,Z4862⟩⟩⟩,⟨⟨⟨⟨Z35,Z5067,Z35,Z35⟩,⟨(R u93 Z1077 93),Z6008,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6780 u16 16) u80 80),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u24 Z2856 24),(R Z7770 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5255 u60 60) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1323,(R (R Z6174 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2241,Z7044,Z2241,Z2241⟩,Z3305⟩,⟨⟨Z459,Z5521,Z459,Z459⟩,⟨(R u93 Z1493 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R Z718 u80 80),(R (R Z5705 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1756 102),Z6556,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2614 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5125,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z6048,Z1146,Z1146⟩,⟨(R u109 Z2115 109),(R Z6810 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R Z7805 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z5286 u39 39) u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1358,Z6210,Z1358,Z1358⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7136 u64 64),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3339⟩,⟨⟨(R Z508 u76 76),(R (R Z5574 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1509 29),Z6388,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),Z7383,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3651⟩,⟨⟨Z776,(R (R Z5762 u39 39) u103 103),Z776,Z776⟩,⟨Z1819,Z6596,Z1819,Z1819⟩,⟨(R u84 Z2667 84),(R (R Z7477 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z4766⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5174,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),Z6088,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2176,Z6852,Z2176,Z2176⟩,Z2992⟩,⟨⟨Z343,Z5421,Z343,Z343⟩,⟨Z1394,Z6258,Z1394,Z1394⟩,⟨(R u109 Z2324 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3452⟩,⟨⟨Z557,(R (R Z5614 u60 60) u124 124),Z557,Z557⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6434,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2528 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1835,Z6640,Z1835,Z1835⟩,⟨(R u102 Z2768 102),(R Z7580 u104 104),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z4816⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5220,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z6132,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2219,(R (R Z6917 u16 16) u80 80),Z2219,Z2219⟩,(R Z3051 u127 127)⟩,⟨⟨(R u24 Z369 24),Z5469,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1440,(R (R Z6300 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2361 109),Z7262,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3500⟩,⟨⟨(R u12 Z585 12),Z5666,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6516,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3818⟩,⟨⟨(R u84 Z1024 84),Z5958,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1867 u104 104),Z6704,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2817,(R Z7709 u104 104),Z2817,Z2817⟩,(R (R Z4876 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5091,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z6018,Z1095,Z1095⟩,⟨Z2048,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2048,Z2048⟩,⟨Z2871,(R Z7774 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z276,Z5262,Z276,Z276⟩,⟨Z1333,Z6182,Z1333,Z1333⟩,⟨(R u12 Z2249 12),(R (R Z7069 u16 16) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u12 Z474 12),Z5527,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1497 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2467,Z7314,Z2467,Z2467⟩,Z3618⟩,⟨⟨Z722,(R (R Z5725 u39 39) u103 103),Z722,Z722⟩,⟨(R (R Z1788 u33 33) u39 39),Z6564,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2626,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2626,Z2626⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1153 24),Z6060,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z2133 u97 97),(R Z6831 u104 104),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2953,(R Z7813 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z302,Z5292,Z302,Z302⟩,⟨Z1368,Z6220,Z1368,Z1368⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7173 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3357⟩,⟨⟨Z512,Z5588,Z512,Z512⟩,⟨(R u93 Z1529 93),Z6408,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3691⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5766 u39 39) u103 103),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1823,(R Z6608 u104 104),Z1823,Z1823⟩,⟨Z2681,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2681,Z2681⟩,(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5180 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,Z6096,Z1200,Z1200⟩,⟨Z2182,(R Z6858 u104 104),Z2182,Z2182⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z5428 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1406,Z6268,Z1406,Z1406⟩,⟨Z2329,Z7210,Z2329,Z2329⟩,Z3460⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6442,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2532 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3769⟩,⟨⟨(R u84 Z968 84),Z5841,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1846,Z6658,Z1846,Z1846⟩,⟨Z2773,(R Z7607 u104 104),Z2773,Z2773⟩,Z4822⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5236,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1255 29),(R Z6140 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,(R (R Z6937 u16 16) u80 80),Z2224,Z2224⟩,Z3158⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5486 u39 39) u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z6312 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),Z7273,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5680 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6528,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3843⟩,⟨⟨(R u84 Z1031 84),Z5974,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),Z6735,(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R Z2836 u103 103),Z7738,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27250 ok27250)
