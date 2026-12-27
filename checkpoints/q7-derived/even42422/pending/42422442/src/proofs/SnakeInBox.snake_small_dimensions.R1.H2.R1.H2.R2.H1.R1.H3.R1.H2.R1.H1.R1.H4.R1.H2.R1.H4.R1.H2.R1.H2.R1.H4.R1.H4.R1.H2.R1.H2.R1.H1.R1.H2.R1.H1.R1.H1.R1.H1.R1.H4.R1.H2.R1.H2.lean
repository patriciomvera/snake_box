import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135012667535679552) (lf 57349) (lf 57349)) (node (lf 127555698213028) (lf 8265105214304626065460) (lf 127555698213028) (lf 127555698213028)) (node (lf 62127843434569) (lf 8707538817509052563464) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298262528114529304756) (lf 8560226106682844512324) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9597722763) (lf 864774698855563288) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 138553498501216) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 134149814779916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326231)) (node (node (lf 117110136316053) (lf 6715389548831227346974) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 1130511268676403222) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 9076626829067826954262) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490135)) (node (node (lf 1269907) (lf 105564659515436) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 936856485035114564) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 135255500439656) (lf 6912794663) (lf 6912794663)) (lf 89620667564060))) (node (node (node (lf 1409359877) (lf 116555749425219) (lf 1409359877) (lf 1409359877)) (node (lf 7315234829) (lf 116560447045686) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 8707601867903835865096) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597305) (lf 1153035867104346182) (lf 7852597305) (lf 7852597305))) (node (node (lf 774704907278172292) (lf 6420178592157042720796) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307581975) (lf 1130533257969762312) (lf 34638307581975) (lf 34638307581975)) (node (lf 680011) (lf 130851414065166) (lf 680011) (lf 680011)) (lf 3195173)) (node (node (lf 87421443301523) (lf 810734799177547806) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575917) (lf 16845930564) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 129753378816036) (lf 827459) (lf 827459)) (lf 3260777)) (node (node (lf 10551960982613777399822) (lf 9298167914032467279916) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035945575395639430) (lf 1130534361642156102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 140751985213476) (lf 7449976939) (lf 7449976939)) (lf 89620801781790))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 117660629778496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771093) (lf 1153029265873731592) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445872513900345000124) (lf 1108004269548552272) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5435940877) (lf 95667980976156) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 698140415144149006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 140751985033230) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424567)) (node (node (lf 7896026205551489900690) (lf 8265105202209998159902) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12684992669) (lf 16509747227) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 17181376568) (lf 1925283) (lf 1925283)) (lf 3219847)) (node (node (lf 10773348927598900822020) (lf 105564793733166) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214667) (lf 138005085618292) (lf 5302214667) (lf 5302214667)) (node (lf 16040935654) (lf 8781541983078813581350) (lf 16040935654) (lf 16040935654)) (lf 1135001672419401772))) (node (node (node (lf 11208302727) (lf 7084333434206809341976) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 117655261069390) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 1108004264716713992) (lf 135804250415315) (lf 135804250415315)) (node (lf 3482023) (lf 140753998905462) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 954848888547246108) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1130534357884059662) (lf 12953526455) (lf 12953526455)) (node (lf 1810589) (lf 8707800032884510294036) (lf 1810589) (lf 1810589)) (lf 3293511)) (node (node (lf 101715094462601) (lf 810742495758942252) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 1071947981182058534) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 17181491270) (lf 15638241445) (lf 15638241445)) (lf 954852741401444376)) (node (node (lf 12282290311) (lf 1135002771931398190) (lf 12282290311) (lf 12282290311)) (node (lf 1062970472298791108) (lf 140754334695542) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16443662547) (lf 1153030368606601272) (lf 16443662547) (lf 16443662547)) (lf 1135006073083625524)))) (node (node (node (node (lf 1138821) (lf 5235081283) (lf 1138821) (lf 1138821)) (node (lf 127555698196616) (lf 123157382692916) (lf 127555698196616) (lf 127555698196616)) (node (lf 7583965263) (lf 107761266884616) (lf 7583965263) (lf 7583965263)) (node (lf 13798700558169410289718) (lf 1153035866970128452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13624270987) (lf 10201137176) (lf 13624270987) (lf 13624270987)) (node (lf 6936804533563976614036) (lf 9127813128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509721) (lf 140751985016844) (lf 123709622509721) (lf 123709622509721)) (lf 3490073)) (node (node (lf 7822122132367603810436) (lf 7895981169550786134046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056381) (lf 1130531059885998102) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 1153035863883120662) (lf 141302345490649) (lf 141302345490649)) (lf 3473755)) (node (node (lf 10478164980977407000588) (lf 954857684640317484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 1130533261996294212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 17181802604) (lf 15638257831) (lf 15638257831)) (lf 10940022812))) (node (node (node (lf 2483134469) (lf 14227767363) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 12214730806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308434414017740820) (lf 7674593206973476683784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1024123) (lf 1108004268877463622) (lf 1024123) (lf 1024123))) (node (node (lf 5301985295) (lf 711654510547943452) (lf 5301985295) (lf 5301985295)) (node (lf 135802505339063) (lf 1130538755527983112) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 7674593210272011567118) (lf 1810635) (lf 1810635)) (lf 3326245)) (node (node (lf 100615985504407) (lf 100066161770526) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 16845946950) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 17181212708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244399)) (node (node (lf 999903581552459926) (lf 138550008840236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 40136939708425) (lf 138003206504528) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 1153055656032239652) (lf 68727060930605) (lf 68727060930605)) (lf 10603749406))) (node (node (node (lf 1006706695) (lf 702645109585575960) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 7516831816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406084) (lf 8707754990291166740488) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249042656) (lf 8781713142954398154832) (lf 17249042656) (lf 17249042656))) (node (node (lf 106505) (lf 9297969746852769595420) (lf 106505) (lf 106505)) (node (lf 31339772813337) (lf 738675560569667598) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 107762072190996) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 13745439023113) (lf 1134993975838375966) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 2097403) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 127556503011396) (lf 7315726437) (lf 7315726437)) (lf 3441021)) (node (node (lf 15369347237) (lf 963865983540903982) (lf 15369347237) (lf 15369347237)) (node (lf 15906513099) (lf 1130533264412213352) (lf 15906513099) (lf 15906513099)) (node (lf 16040902830) (lf 8781587019075087368230) (lf 16040902830) (lf 16040902830)) (lf 864786796906020910))) (node (node (node (lf 13355835527) (lf 6715425574329711493144) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 917582) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 8781713103371979554824) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 1153056760509939822) (lf 3178761) (lf 3178761))) (node (node (lf 46732801187861) (lf 10469621788) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 1130494775867523092) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338127) (lf 8707908119275567382548) (lf 6510338127) (lf 6510338127)) (lf 3457353)) (node (node (lf 119307280490633) (lf 8264952087519248678956) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 1130511270958104632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 130855843250256) (lf 16443547845) (lf 16443547845)) (lf 1134996726496591896)) (node (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970471896088716) (lf 6051171642093026263048) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389566517) (lf 1044953873154637880) (lf 8389566517) (lf 8389566517)) (lf 864791188308672547)))) (node (node (node (node (lf 1204359) (lf 138546787188803) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 864791189248278582) (lf 11745452171) (lf 11745452171)) (node (lf 7584096337) (lf 127552476479496) (lf 7584096337) (lf 7584096337)) (node (lf 135805928259766) (lf 1153049061109858372) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 24740957888517) (lf 116558433779736) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002857884217955877012) (lf 882790748243132424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905638552) (lf 972859992413749262) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3490077)) (node (node (lf 7822230220957885309060) (lf 94568603549726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056383) (lf 11007123492) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 8707908120375079010326) (lf 141302345474257) (lf 141302345474257)) (lf 3440993)) (node (node (lf 846763051944411276) (lf 11543363628) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 1130538759554515012) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 17181868148) (lf 16577781959) (lf 16577781959)) (lf 810737553727979550))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 105560633098304) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704738771155) (lf 1153012773199069192) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056427) (lf 8781713137456840015942) (lf 2056427) (lf 2056427))) (node (node (lf 96217938911367) (lf 6715389547731715719196) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 1130511268005314572) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 972891878251429902) (lf 1827019) (lf 1827019)) (lf 3260711)) (node (node (lf 118209782161559) (lf 9298023791147809767454) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 1769627) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 17181229094) (lf 1876163) (lf 1876163)) (lf 3252619)) (node (node (lf 319523) (lf 7084369475098456277038) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 1130534362313244752) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484325) (lf 7674728331454972461094) (lf 16980484325) (lf 16980484325)) (lf 819749701120606252))) (node (node (node (lf 1543626759) (lf 8264852997332330070040) (lf 1543626759) (lf 1543626759)) (node (lf 532527) (lf 14362001480) (lf 532527) (lf 532527)) (node (lf 1761367) (lf 8560226073697495678984) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 1153052360450097232) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1225023080049508360) (lf 9297978754052024352796) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825655833) (lf 891797947900542990) (lf 3825655833) (lf 3825655833)) (node (lf 15101305045) (lf 134150351650836) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 10330428896601853558792) (lf 7084333445201925619756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243487) (lf 1130511269750145062) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 135253084520516) (lf 7315693637) (lf 7315693637)) (lf 3383707)) (node (node (lf 125906229502117) (lf 11677581358) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906463885) (lf 140753058881640) (lf 15906463885) (lf 15906463885)) (node (lf 7584211049) (lf 1071975469710950438) (lf 7584211049) (lf 7584211049)) (lf 864790095440904244))) (node (node (node (lf 1122313) (lf 8264952076524132401176) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 1135023662652325972) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1153052355618258952) (lf 118211661586583) (lf 118211661586583)) (lf 3457291)) (node (node (lf 117108257235091) (lf 963856089681149980) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 138003206012948) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 101165136543766) (lf 6375989279) (lf 6375989279)) (lf 3391829)) (node (node (lf 972861642219094152) (lf 819749695416352812) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441906360) (lf 1130531062167699512) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 15571026024) (lf 7449944167) (lf 7449944167)) (lf 774708756574732316)) (node (node (lf 12416508041) (lf 954862082686779444) (lf 12416508041) (lf 12416508041)) (node (lf 61028331806735) (lf 6124985639985762959368) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664576181) (lf 1153055657374416952) (lf 139104664576181) (lf 139104664576181)) (lf 1135007169977540662)))) (node (node (node (node (lf 1335435) (lf 117653516173379) (lf 1335435) (lf 1335435)) (node (lf 7315234859) (lf 105565330604086) (lf 7315234859) (lf 7315234859)) (node (lf 16309215443) (lf 17180983304) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 8560226107782356140102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772698647) (lf 936833943771676680) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 107761669537806) (lf 778333) (lf 778333)) (lf 3440927)) (node (node (lf 47832447000599) (lf 783713204097630238) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056363) (lf 12349038648) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 1153056754604359702) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3539297)) (node (node (lf 8117414155484147122316) (lf 8265105209906579554348) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 138003206422598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 8707755005684329529380) (lf 1908841) (lf 1908841)) (lf 864777994370547742))) (node (node (node (lf 13221568645) (lf 138549404860528) (lf 13221568645) (lf 13221568645)) (node (lf 7449468943) (lf 9298113881832055013440) (lf 7449468943) (lf 7449468943)) (node (lf 134705007239381) (lf 972885280778911752) (lf 134705007239381) (lf 134705007239381)) (node (lf 114852565098911132447113276) (lf 1153056757825585222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95668115988618) (lf 783712102304301084) (lf 95668115988618) (lf 95668115988618)) (node (lf 7010591510958326464662) (lf 1130534357749841932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 1044953870336065550) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 118208171532423) (lf 1008893184392675358) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980123837) (lf 16846225512) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 129754720993336) (lf 1892547) (lf 1892547)) (lf 3449251)) (node (node (lf 1466531) (lf 864786791201767470) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023300) (lf 140754334384208) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1957999) (lf 1153029267886997542) (lf 1957999) (lf 1957999)) (lf 954857684640227372))) (node (node (node (lf 4764917767) (lf 7895981166252251250712) (lf 4764917767) (lf 4764917767)) (node (lf 7583834157) (lf 116555749425230) (lf 7583834157) (lf 7583834157)) (node (lf 12618104422856248672278) (lf 1153035862943596552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 1099005866923688040) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 7896071240443822080028) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 118757658837006) (lf 4362543129) (lf 4362543129)) (node (lf 1810645) (lf 7674737328758622568468) (lf 1810645) (lf 1810645)) (lf 3293509)) (node (node (lf 1261038683667202056) (lf 8264925065921484406828) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12819292335) (lf 1130517866820010022) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 127556637229126) (lf 6778560549) (lf 6778560549)) (lf 774708756306296856)) (node (node (lf 10847144912193109418018) (lf 8265105211006091182126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906513037) (lf 1130538762373087342) (lf 15906513037) (lf 15906513037)) (node (lf 7584161873) (lf 1153049059096592422) (lf 7584161873) (lf 7584161873)) (lf 954862082686738484))) (node (node (node (lf 10268778629) (lf 100065759117336) (lf 10268778629) (lf 10268778629)) (node (lf 93091568025198314593337364) (lf 123159664394326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 90169349013516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773)) (node (node (lf 99516339658901) (lf 1134992876326748188) (lf 99516339658901) (lf 99516339658901)) (node (lf 516123) (lf 10403102742) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 14496743446) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 237595) (lf 864785691690139692) (lf 237595) (lf 237595)) (node (lf 680003) (lf 1130538758749208632) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 16510550134) (lf 7449927751) (lf 7449927751)) (lf 85766739353628)) (node (node (lf 15637880997) (lf 12080234548) (lf 15637880997) (lf 15637880997)) (node (lf 100949364644900102929465358) (lf 8781316786604770230280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980628) (lf 8560181070686570725444) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 963875879145439267))))) (node (node (node (node (node (lf 548871) (lf 12886237248) (lf 548871) (lf 548871)) (node (lf 127554490237064) (lf 963869283820683316) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436465225) (lf 90169080578056) (lf 5436465225) (lf 5436465225)) (node (lf 1135041811574325428) (lf 8707800059272789360708) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11476770955) (lf 9298023787849274884120) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025301) (lf 16912449648) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 135249326424076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375385)) (node (node (lf 117108525670533) (lf 7084324430306089467934) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 1130512368188047382) (lf 1548467) (lf 1548467)) (node (lf 193520556818512) (lf 9002893895968383074326) (lf 193520556818512) (lf 193520556818512)) (lf 3359067)) (node (node (lf 1269899) (lf 94565516771372) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 1130517868833275972) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 17181769832) (lf 16040927463) (lf 16040927463)) (lf 85769423708188))) (node (node (node (lf 2483101701) (lf 1135023665269669972) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 963870383332311094) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879364) (lf 8781388844198808289288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105818168) (lf 1044953874094161990) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1171471) (lf 6641539521041959993372) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 1071941932593037320) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 134149948997646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227941)) (node (node (lf 100615582834835) (lf 9297969747952281223198) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575901) (lf 13288128539) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 130852890460196) (lf 876647) (lf 876647)) (lf 3309929)) (node (node (lf 86441664369572064459407374) (lf 123156845821996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575395639430) (lf 1130537660177088582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 8707908128071660404772) (lf 16040960235) (lf 16040960235)) (lf 86868935335966))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (node (lf 1071952929991475342) (lf 123158187999296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206597) (lf 7674737322161552801800) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445872513899808129212) (lf 140751985573968) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122889) (lf 7084360458003596869660) (lf 122889) (lf 122889)) (node (lf 9076653868811560468630) (lf 1130485979371716622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 8707908115977032499214) (lf 1810525) (lf 1810525)) (lf 3522871)) (node (node (lf 7896026202252887867526) (lf 963857189192777758) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091053) (lf 16509788278) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 108864805060676) (lf 1990819) (lf 1990819)) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 95665028399150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925323) (lf 138005219836022) (lf 1925323) (lf 1925323)) (node (lf 131407344877742) (lf 1153030367398641702) (lf 131407344877742) (lf 131407344877742)) (lf 11543085091))) (node (node (node (lf 13355786375) (lf 7895990173451506008088) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 14362001486) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 140751984984072) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 1153051262549065832) (lf 3514795) (lf 3514795))) (node (node (lf 29139004497941) (lf 10469572636) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 1130485979774369812) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 1153035863748902932) (lf 16980353181) (lf 16980353181)) (lf 3342663)) (node (node (lf 119307280507017) (lf 810742496161595436) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197744825) (lf 1130534359494672422) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 14497218640) (lf 16443613413) (lf 16443613413)) (lf 954846689523949592)) (node (node (lf 15503646887) (lf 11677859886) (lf 15503646887) (lf 15503646887)) (node (lf 990906280788394124) (lf 76974940848136) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577880275) (lf 8707800052675719594040) (lf 16577880275) (lf 16577880275)) (lf 1135006070465912884)))) (node (node (node (node (lf 1204357) (lf 13086867528) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 12080513076) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 108860778528776) (lf 62128917192777) (lf 62128917192777)) (node (lf 135805995245751) (lf 1044953873959944260) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7453250302387237781643) (lf 963853888912998424) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1130493675550572552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622493337) (lf 8707908114877520871436) (lf 123709622493337) (lf 123709622493337)) (lf 3375389)) (node (node (lf 7822230220957885309074) (lf 8264916051025648255006) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 1130534358420930582) (lf 1564851) (lf 1564851)) (node (lf 141302345490641) (lf 1062968269382451222) (lf 141302345490641) (lf 141302345490641)) (lf 3318163)) (node (node (lf 10478164998020038606868) (lf 963864884029276204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940565910645915652) (lf 1071964473856475204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577847527) (lf 135255903092846) (lf 16577847527) (lf 16577847527)) (lf 10469531676))) (node (node (node (lf 4630618117) (lf 1008923975214694486) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 138550679928886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726246480931749908) (lf 972868788104249352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007731) (lf 140751985492038) (lf 1007731) (lf 1007731))) (node (node (lf 25840603750411) (lf 9297870667660967264284) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107859607) (lf 140747891343368) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 972868788506902542) (lf 2056413) (lf 2056413)) (lf 3162407)) (node (node (lf 118208171548823) (lf 864777995108745246) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 13959913552) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 114360350015526) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 999903581552459918) (lf 7084360467899201519662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874311) (lf 1130531063778312272) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429734148749317144620) (lf 7674674288259443916838) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 783720904101576748))) (node (node (node (lf 1543577607) (lf 7895909108658213191704) (lf 1543577607) (lf 1543577607)) (node (lf 4362461229) (lf 639048) (lf 4362461229) (lf 4362461229)) (node (lf 8117540287063797563540) (lf 9002902895471056437256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249042624) (lf 9003074071839315427408) (lf 17249042624) (lf 17249042624))) (node (node (lf 5435924489) (lf 98966515908636) (lf 5435924489) (lf 5435924489)) (node (lf 3825655861) (lf 747682759824424974) (lf 3825655861) (lf 3825655861)) (node (lf 8389369941) (lf 114359142055956) (lf 8389369941) (lf 8389369941)) (lf 3375425)) (node (node (lf 31337759301653) (lf 10604118046) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 828752501791981604) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 129755526299716) (lf 7852597349) (lf 7852597349)) (lf 3473789)) (node (node (lf 12148056197) (lf 1008901980485697582) (lf 12148056197) (lf 12148056197)) (node (lf 14027415693) (lf 1130534363923857512) (lf 14027415693) (lf 14027415693)) (node (lf 131407344877742) (lf 9002947947960004640806) (lf 131407344877742) (lf 131407344877742)) (lf 95668451278894))) (node (node (node (lf 11208417415) (lf 7084360455804573614104) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 16912449614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 9003074032256896827400) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 1153056760912593012) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840614172431630340) (lf 954848890426392604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 1130511268542185492) (lf 12416622745) (lf 12416622745)) (node (lf 6510338079) (lf 9003056024455457079316) (lf 6510338079) (lf 6510338079)) (lf 3359055)) (node (node (lf 119309428007061) (lf 9297969755648862617644) (lf 119309428007061) (lf 119309428007061)) (node (lf 1153027620231151800) (lf 1130512370469748792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 134154378182736) (lf 16443547813) (lf 16443547813)) (lf 1134990677303123992)) (node (node (lf 12416508069) (lf 7822284277342989189172) (lf 12416508069) (lf 12416508069)) (node (lf 1062970472298741900) (lf 8707502788712033533960) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7852433461) (lf 1098997068683182136) (lf 7852433461) (lf 7852433461)) (lf 954863182198366262)))) (node (node (node (node (lf 1335431) (lf 589891) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 7822284278442500816950) (lf 15772016811) (lf 15772016811)) (node (lf 1835217) (lf 129751499767816) (lf 1835217) (lf 1835217)) (node (lf 135805928128694) (lf 1153051260133146692) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 95118293049483) (lf 8265105198911463276568) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 1130511267736879112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374647448) (lf 90169483231246) (lf 119311374647448) (lf 119311374647448)) (lf 3522845)) (node (node (lf 1237015) (lf 7084333437505344225310) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 16845668388) (lf 1466539) (lf 1466539)) (node (lf 141302345441489) (lf 1153049058022850582) (lf 141302345441489) (lf 141302345441489)) (lf 3473761)) (node (node (lf 990878240020267148) (lf 8265096202707324796972) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 47834058006599) (lf 140754334285892) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 17181884534) (lf 16577781927) (lf 16577781927)) (lf 810734798842003486))) (node (node (node (lf 9463472261) (lf 1135030262339436640) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1135012667535769664) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 7674674271766769500168) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072701) (lf 9003074066341757288518) (lf 2072701) (lf 2072701))) (node (node (lf 783713206178758790) (lf 94568469331996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 1130512367516958732) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056415) (lf 8707800029585975410702) (lf 2056415) (lf 2056415)) (lf 3309863)) (node (node (lf 100615985488019) (lf 105563719991326) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559221) (lf 1769595) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 108863999754296) (lf 1876131) (lf 1876131)) (lf 3277175)) (node (node (lf 1351843) (lf 819750794525327406) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 1130537660848177232) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 972885282792177702) (lf 15906676909) (lf 15906676909)) (lf 864785697394393132))) (node (node (node (lf 2617368583) (lf 86871619387416) (lf 2617368583) (lf 2617368583)) (node (lf 7583834159) (lf 15033172040) (lf 7583834159) (lf 7583834159)) (node (lf 65426780905495) (lf 8707800026287440527368) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 1153055658985029712) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 1130512367651176462) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843421) (lf 135249863294996) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 1261021641035644936) (lf 783720898397323308) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575607) (lf 891803996086911014) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 17181474884) (lf 7315693605) (lf 7315693605)) (lf 734172511369134104)) (node (node (lf 8412526040113556504708) (lf 7896161322331974303790) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832771269) (lf 1130534364192292972) (lf 14832771269) (lf 14832771269)) (node (lf 7584211025) (lf 1108004266729979942) (lf 7584211025) (lf 7584211025)) (lf 864790088998453300))) (node (node (node (lf 4899151881) (lf 98966247473176) (lf 4899151881) (lf 4899151881)) (node (lf 64325255864341) (lf 14227996756) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 1153055654153191432) (lf 135804116164759) (lf 135804116164759)) (lf 3375377)) (node (node (lf 99516339626131) (lf 9298122869240100470812) (lf 99516339626131) (lf 99516339626131)) (node (lf 499739) (lf 1130531059751780372) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 107762206408726) (lf 15101321431) (lf 15101321431)) (lf 3424597)) (node (node (lf 972878684850667668) (lf 8264961094718503436332) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 1130533261190987832) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 15839461484) (lf 7047274567) (lf 7047274567)) (lf 774704902311346204)) (node (node (lf 15637880999) (lf 98963563282484) (lf 15637880999) (lf 15637880999)) (node (lf 61028197523471) (lf 7305577260705321746440) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 1153056756886061112) (lf 139104664461525) (lf 139104664461525)) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 7516831811) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 12214403126) (lf 4094009381) (lf 4094009381)) (node (lf 14430134419) (lf 6125057697579801018376) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 8707800060372300988486) (lf 7986913385) (lf 7986913385))) (node (node (lf 10537246853) (lf 10201464856) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 1130517864806744072) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 114358739402766) (lf 761939) (lf 761939)) (lf 3473695)) (node (node (lf 47832446984211) (lf 9297942726354516951070) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056347) (lf 16845832248) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 107763145932836) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162467)) (node (node (lf 1302559) (lf 963864885774172204) (lf 1302559) (lf 1302559)) (node (lf 126458200121538) (lf 1130531063107223622) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584161865) (lf 8781541981979301953572) (lf 7584161865) (lf 7584161865)) (lf 86866250981406))) (node (node (node (lf 10000375941) (lf 138546787516483) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 116561118134336) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237781) (lf 8560172030501967134728) (lf 121510599237781) (lf 121510599237781)) (node (lf 141304224719085) (lf 1044953874765250640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95668115988614) (lf 7822203199355556839452) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651925158) (lf 1130537656284774412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1062968268845580302) (lf 1728667) (lf 1728667)) (lf 3424565)) (node (node (lf 118209782210711) (lf 86868935426078) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 15838961772) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 130854232637496) (lf 1892515) (lf 1892515)) (lf 3506553)) (node (node (lf 1351717) (lf 7822284274044454305838) (lf 1351717) (lf 1351717)) (node (lf 12101424440460528091144) (lf 138004280311912) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129856700463) (lf 7674737338654227218470) (lf 62129856700463) (lf 62129856700463)) (lf 94568939651116))) (node (node (node (lf 4765048839) (lf 774702706307989528) (lf 4765048839) (lf 4765048839)) (node (lf 925741) (lf 1135023662652096590) (lf 925741) (lf 925741)) (node (lf 12618104419007622332438) (lf 1044953869933412360) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3350935) (lf 1108013066178445416) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 864776897878818844) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 1130531059349127182) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353237) (lf 972886381095862292) (lf 16980353237) (lf 16980353237)) (lf 3342661)) (node (node (lf 84122774184073) (lf 783720900679024684) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 138003206160422) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 129755660517446) (lf 15906709733) (lf 15906709733)) (lf 810737553325326360)) (node (node (lf 10847144907794593103878) (lf 963865985285799982) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906611397) (lf 140754334629998) (lf 15906611397) (lf 15906611397)) (node (lf 13577312605488510992464) (lf 7674728341350577111096) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 963869287243235380))) (node (node (node (lf 83572078723204) (lf 864774696573861912) (lf 83572078723204) (lf 83572078723204)) (node (lf 101716973740197) (lf 14362214486) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 114358605185036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277077)) (node (node (lf 117108525703317) (lf 10469900316) (lf 117108525703317) (lf 117108525703317)) (node (lf 1007679) (lf 16845553686) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 127553416003606) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408215)) (node (node (lf 253979) (lf 7896071249239915102252) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 140754334187576) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 2097368) (lf 7449927719) (lf 7449927719)) (lf 85767142006812)) (node (node (lf 15637717129) (lf 8265096207105371308084) (lf 15637717129) (lf 15637717129)) (node (lf 100949364644900102929432590) (lf 9002677715489687502856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513980596) (lf 9002902928456405270596) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 963875879145463872))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885450816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 117659824472116) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62128917192783) (lf 91268592222216) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 8781587035567761784900) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 105563317338136) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460757) (lf 1130485978969063432) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622509781) (lf 17181016076) (lf 123709622509781) (lf 123709622509781)) (lf 3408153)) (node (node (lf 117110136348821) (lf 774706002561171486) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 936833944711200790) (lf 1548459) (lf 1548459)) (node (lf 193520556802128) (lf 972891878788300822) (lf 193520556802128) (lf 193520556802128)) (lf 3391835)) (node (node (lf 1286173) (lf 1135001672419442732) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 138003206406212) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577798375) (lf 134156257230956) (lf 16577798375) (lf 16577798375)) (lf 1134996726765027356))) (node (node (node (lf 4630585349) (lf 1135023662652096579) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 117659958689846) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200348022960848916) (lf 9002749773083725561864) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716105719864) (lf 1062968272603676742) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 3154370575) (lf 7084261378811794538524) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 1130534357481406472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 135249460641806) (lf 1827037) (lf 1827037)) (lf 3260709)) (node (node (lf 118207768879251) (lf 98966650126366) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389140541) (lf 13288824902) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 134151425392676) (lf 843843) (lf 843843)) (lf 3244397)) (node (node (lf 855771350710796430) (lf 1135001672419770412) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453701) (lf 1130538759688732742) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 1153049058962374692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1134993975838007326))) (node (node (node (lf 13221798021) (lf 5829873772398985314328) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260750) (lf 12885819456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 972886380290555912) (lf 121510330671253) (lf 121510330671253)) (node (lf 9335178535360133824700) (lf 8707908152260916215888) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5435940873) (lf 810733699665920028) (lf 5435940873) (lf 5435940873)) (node (lf 1515577) (lf 10403037198) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1153049057485979662) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 7896026205551489900678) (lf 117658348077086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091037) (lf 16846340214) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 114362363281476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391869)) (node (node (lf 12148121765) (lf 11677532206) (lf 12148121765) (lf 12148121765)) (node (lf 1663115) (lf 17181638811) (lf 1663115) (lf 1663115)) (node (lf 131407344877742) (lf 972891879862042662) (lf 131407344877742) (lf 131407344877742)) (lf 11544059948))) (node (node (node (lf 10134610055) (lf 783709905562746904) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 15033172046) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 8707908112678497615880) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 1153055660595642472) (lf 3547567) (lf 3547567))) (node (node (lf 46731190542357) (lf 963856087936253980) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 9932333076) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 1062968269248233492) (lf 1826911) (lf 1826911)) (lf 3375433)) (node (node (lf 119309428007063) (lf 7822230229749414133804) (lf 119309428007063) (lf 119309428007063)) (node (lf 141300197728441) (lf 1130537658029604902) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 127557308317776) (lf 15906676933) (lf 15906676933)) (lf 89620399128600)) (node (node (lf 100617059360903) (lf 138550143057966) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062963874826322060) (lf 8707493781512778776584) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2007157) (lf 8781587028970692018232) (lf 2007157) (lf 2007157)) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 116553870278723) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 138550545711156) (lf 11611234443) (lf 11611234443)) (node (lf 6510223433) (lf 114358336749576) (lf 6510223433) (lf 6510223433)) (node (lf 135805189939383) (lf 1062968272469459012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1155085) (lf 1008889885857792024) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 747682759421771784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687700) (lf 1153049057351761932) (lf 123159866687700) (lf 123159866687700)) (lf 3391773)) (node (node (lf 7822230218758660702340) (lf 774706004842872862) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 1130537656955863062) (lf 1564843) (lf 1564843)) (node (lf 123709890961617) (lf 1108004265656238102) (lf 123709890961617) (lf 123709890961617)) (lf 3375457)) (node (node (lf 10478164998020038606860) (lf 94565516820524) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295801989) (lf 1130534361507938372) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 17181818990) (lf 16040911047) (lf 16040911047)) (lf 774708756708950046))) (node (node (node (lf 2483200005) (lf 1135024764781297750) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674252) (lf 12885491776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308438262509764628) (lf 8707610875103090622472) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072827) (lf 8707908146763358076998) (lf 2072827) (lf 2072827))) (node (node (lf 43433863667727) (lf 86871887822876) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 140754333794312) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 972886380693209102) (lf 1810587) (lf 1810587)) (lf 3211559)) (node (node (lf 100615582834823) (lf 7822284265248361283614) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094009373) (lf 16846028880) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 14496874534) (lf 1925349) (lf 1925349)) (lf 3457393)) (node (node (lf 8191210140077751713934) (lf 7896017207143898185774) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453641) (lf 1130533262801600592) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484331) (lf 972878685722312742) (lf 16980484331) (lf 16980484331)) (lf 810742501865848876))) (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (node (lf 385069) (lf 1135023662652096584) (lf 385069) (lf 385069)) (node (lf 9003002018649834406036) (lf 1153030365385375752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304157438144) (lf 1153051260938453072) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 663565) (lf 7084369465202851627036) (lf 663565) (lf 663565)) (node (lf 35737953558553) (lf 1130494775464869902) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 14496727060) (lf 6241820701) (lf 6241820701)) (lf 3408193)) (node (node (lf 31337759301641) (lf 138549069316126) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 1130534359360454692) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 130855037943876) (lf 7047258181) (lf 7047258181)) (lf 3506557)) (node (node (lf 15369412773) (lf 95665028448302) (lf 15369412773) (lf 15369412773)) (node (lf 15906463941) (lf 1130537662458789992) (lf 15906463941) (lf 15906463941)) (node (lf 7584211053) (lf 1153035864956862502) (lf 7584211053) (lf 7584211053)) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 810731500642664472) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 9298167936022699835476) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1153051256106614792) (lf 135804250415255) (lf 135804250415255)) (lf 3293449)) (node (node (lf 86321931657363) (lf 9298113862040845713436) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 1130512368053829652) (lf 12953526425) (lf 12953526425)) (node (lf 6376054863) (lf 1153049057888632852) (lf 6376054863) (lf 6376054863)) (lf 3457359)) (node (node (lf 119309428007049) (lf 98967589650476) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922748) (lf 1130517868027969592) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 135253889826896) (lf 15369543845) (lf 15369543845)) (lf 10939990040)) (node (node (lf 11208532105) (lf 9298023803242437673012) (lf 11208532105) (lf 11208532105)) (node (lf 61028331806791) (lf 1152999579059339272) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329169461) (lf 1108004267937939512) (lf 68727329169461) (lf 68727329169461)) (lf 963870381587324982)))) (node (node (node (node (lf 1597575) (lf 1597512) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 864791191529979958) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 134149546344456) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 1153052359644790852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537246859) (lf 117657945423896) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 891797947497889800) (lf 1499191) (lf 1499191)) (node (lf 123159866687640) (lf 91268994875406) (lf 123159866687640) (lf 123159866687640)) (lf 3359007)) (node (node (lf 30238650343447) (lf 7895990176750040891422) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056371) (lf 11141341222) (lf 2056371) (lf 2056371)) (node (lf 9445746397716005191888) (lf 9076870023447705403414) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490145)) (node (node (lf 990895282651873428) (lf 9298113870836938735660) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217785703672605851654) (lf 936857584546742342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1153029267752779812) (lf 15503777959) (lf 15503777959)) (lf 819744752982736926))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (node (lf 3154436111) (lf 12885540928) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319301) (lf 7305793433487435923464) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675216444) (lf 1153052359779008582) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 86871016292486) (lf 6715398554930970476572) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802505322663) (lf 936833944040112140) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 8781587005880947834894) (lf 1826971) (lf 1826971)) (lf 3326247)) (node (node (lf 118208171532435) (lf 10603790366) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559213) (lf 2056408) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 114361557975096) (lf 1925351) (lf 1925351)) (lf 3342711)) (node (node (lf 1368227) (lf 819750797209681966) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 1130538760359821392) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484269) (lf 8707745999584586399782) (lf 16980484269) (lf 16980484269)) (lf 94562832375852))) (node (node (node (lf 4764852231) (lf 7084324427007554584600) (lf 4764852231) (lf 4764852231)) (node (lf 925743) (lf 917576) (lf 925743) (lf 925743)) (node (lf 12618104422856248672326) (lf 8781587002582412951560) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 1153056758496673872) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 864776895597117468) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 936833944174329870) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 17181081620) (lf 16980386013) (lf 16980386013)) (lf 3178821)) (node (node (lf 1261038683667218452) (lf 7822203208151649861676) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953575599) (lf 1130512369261789222) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 114362497499206) (lf 7852564549) (lf 7852564549)) (lf 702645109250031640)) (node (node (lf 1368103) (lf 954858786031042606) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 1130537662727225452) (lf 15906513093) (lf 15906513093)) (node (lf 7584194665) (lf 140751985229862) (lf 7584194665) (lf 7584194665)) (lf 98961281540148))) (node (node (node (lf 9740205143286557491204) (lf 7084369463003828371480) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987297813) (lf 138552693194836) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1153056753664835592) (lf 135804653068487) (lf 135804653068487)) (lf 3440913)) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (node (lf 1007677) (lf 1130537656821645332) (lf 1007677) (lf 1007677)) (node (lf 15101321375) (lf 108861718052886) (lf 15101321375) (lf 15101321375)) (lf 3473749)) (node (node (lf 972878684850667656) (lf 819749697698054188) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 1130534360702631992) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 15973679214) (lf 7047274535) (lf 7047274535)) (lf 810737553593761820)) (node (node (lf 15637733513) (lf 1135006070465953844) (lf 15637733513) (lf 15637733513)) (node (lf 100949364644900102929465414) (lf 7674512142180183867400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664461493) (lf 7674737355146901635140) (lf 139104664461493) (lf 139104664461493)) (lf 12214362166)))) (node (node (node (node (lf 7158066364012550996100) (lf 138546787237955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 100063074959414) (lf 3020201997) (lf 3020201997)) (node (lf 8929188018558074372242) (lf 7305649318299359805448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913337) (lf 8781587036667273412678) (lf 7986913337) (lf 7986913337))) (node (node (lf 11610988677) (lf 138548666662936) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 138003205914632) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 14496677902) (lf 761931) (lf 761931)) (lf 3522847)) (node (node (lf 47832447049751) (lf 95668115193886) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 13153894427) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564909264) (lf 108862657576996) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178857)) (node (node (lf 10551960965571011592206) (lf 117659287601196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117661100425350) (lf 1130533262130511942) (lf 117661100425350) (lf 117661100425350)) (node (lf 13282160193960349040712) (lf 9002902910864219226148) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 954852741804097566))) (node (node (node (lf 11074117765) (lf 1335408) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 8265105220901695832128) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771141) (lf 8707745983091911983112) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304224719037) (lf 1062968273274765392) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1006739465) (lf 7895990175650529263644) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 1130538755796418572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 1071975468100337678) (lf 2056395) (lf 2056395)) (lf 3506485)) (node (node (lf 6715326495144419672198) (lf 10603839518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058205) (lf 16846274670) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 134152767569976) (lf 1990891) (lf 1990891)) (lf 3539321)) (node (node (lf 10773348927599370608674) (lf 864786793483468846) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12101532530700077023240) (lf 138004548747372) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13503521126143666995246) (lf 972886382303821862) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 94565516730412))) (node (node (node (lf 9597689991) (lf 94568200896536) (lf 9597689991) (lf 9597689991)) (node (lf 925761) (lf 14227767374) (lf 925761) (lf 925761)) (node (lf 12618104422856248573974) (lf 1062968268442927112) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3416479) (lf 140753059381352) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 9298023790048298139676) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 1130533258372415502) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 8707754996888236507156) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 101715094462613) (lf 9297942734051098345516) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 1130531060959739942) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 134153707094086) (lf 16443580645) (lf 16443580645)) (lf 83567716098072)) (node (node (lf 10847144912192639614982) (lf 117659421818926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832672909) (lf 1130538762775740532) (lf 14832672909) (lf 14832672909)) (node (lf 7986913395) (lf 7674737348549831868472) (lf 7986913395) (lf 7986913395)) (lf 963869282075697204))) (node (node (node (lf 1006739467) (lf 7822284261949826400280) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 14496661516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211543)) (node (node (lf 99516071190661) (lf 138548935098396) (lf 99516071190661) (lf 99516071190661)) (node (lf 1007667) (lf 738675561106538518) (lf 1007667) (lf 1007667)) (node (lf 1585320401457348688) (lf 135249997512726) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424599)) (node (node (lf 1286299) (lf 8265006130714777223212) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 891820488761327684) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 130857453863016) (lf 7986798663) (lf 7986798663)) (lf 954852741669879836)) (node (node (lf 15637880969) (lf 9298113875234985246772) (lf 15637880969) (lf 15637880969)) (node (lf 1712209) (lf 1153002877594271752) (lf 1712209) (lf 1712209)) (node (lf 1135041812513849524) (lf 1153030369411907652) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 105564055928896))))) (node (node (node (node (node (lf 1106053) (lf 10939383880) (lf 1106053) (lf 1106053)) (node (lf 127555698213000) (lf 9298167918430513791028) (lf 127555698213000) (lf 127555698213000)) (node (lf 6510223439) (lf 101164197019656) (lf 6510223439) (lf 6510223439)) (node (lf 7986667575) (lf 9002947964452679057476) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 954846689523990552) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 10402988040) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764505) (lf 1062968268711362572) (lf 119311441764505) (lf 119311441764505)) (lf 3424537)) (node (node (lf 6641530511650192507012) (lf 7822194193255813709854) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548443) (lf 138003206029334) (lf 1548443) (lf 1548443)) (node (lf 123710025179345) (lf 8707800033984021921814) (lf 123710025179345) (lf 123710025179345)) (lf 3440987)) (node (node (lf 10478020865789331144716) (lf 11543314476) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940559313576148996) (lf 1130531062973005892) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 135255768875116) (lf 15638257863) (lf 15638257863)) (lf 1134992876326379548))) (node (node (node (lf 1409392645) (lf 14228414548) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 123157516910646) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308438262509879316) (lf 1153011673687425032) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206715971502136) (lf 1071975471858434118) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 5301854223) (lf 7822131141761518780444) (lf 5301854223) (lf 5301854223)) (node (lf 101717107957911) (lf 1130537656016338952) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 17181032462) (lf 1810643) (lf 1810643)) (lf 3309861)) (node (node (lf 87421443301511) (lf 819742001116659742) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074925) (lf 13288562758) (lf 4094074925) (lf 4094074925)) (node (lf 942147) (lf 135250937036836) (lf 942147) (lf 942147)) (lf 3162479)) (node (node (lf 999886538786652302) (lf 11543642156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259987013) (lf 140754334302278) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1153052357497307172) (lf 1941613) (lf 1941613)) (lf 10940039198))) (node (node (node (lf 1105927) (lf 7084252369413516525592) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 138551351017536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 8560181037701221892104) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224555201) (lf 1153049061915164752) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 663567) (lf 7896017197248293535772) (lf 663567) (lf 663567)) (node (lf 35737953558581) (lf 16845488142) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 90169885884436) (lf 8389402717) (lf 8389402717)) (lf 3473723)) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 2097307) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 14497120324) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 11611185285) (lf 954858784151945262) (lf 11611185285) (lf 11611185285)) (node (lf 14027415749) (lf 17181925592) (lf 14027415749) (lf 14027415749)) (node (lf 16040935598) (lf 8707800042780114944038) (lf 16040935598) (lf 16040935598)) (lf 11543273516))) (node (node (node (lf 11208351879) (lf 95667712540696) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 138546787516494) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1153049057083326472) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 1153056760107286632) (lf 3383707) (lf 3383707))) (node (node (lf 46732801155093) (lf 85769423798300) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 10403086356) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 140751985082388) (lf 6510338135) (lf 6510338135)) (lf 3408201)) (node (node (lf 101715094446217) (lf 7896017206044386557996) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624304824) (lf 1130538757541249062) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 129756331606096) (lf 15906676901) (lf 15906676901)) (lf 83570400452632)) (node (node (lf 127005875364007) (lf 7084369478396991160372) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472298791052) (lf 78074452492296) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 8389566549) (lf 1153035866164822072) (lf 8389566549) (lf 8389566549)) (lf 12080144436)))) (node (node (node (node (lf 1138823) (lf 10939662408) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 864791188845625398) (lf 15772000427) (lf 15772000427)) (node (lf 7583965257) (lf 14496628744) (lf 7583965257) (lf 7583965257)) (node (lf 135805928259798) (lf 140751985475652) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3020136461) (lf 10201186328) (lf 3020136461) (lf 3020136461)) (node (lf 9002839869819446395028) (lf 1130494775062216712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905638552) (lf 1153002877996924942) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3440925)) (node (node (lf 7822230220957683957892) (lf 9297933719155262193694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1130538756467507222) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 140751985098774) (lf 141302345474265) (lf 141302345474265)) (lf 3408225)) (node (node (lf 85837127663780156267462668) (lf 1135001672419491884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 1130537660042870852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 135256305746036) (lf 16040911015) (lf 16040911015)) (lf 774706001822973982))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 954868679756595264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530437) (lf 9002758780282980319240) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 1153049061244076102) (lf 2056435) (lf 2056435))) (node (node (lf 96217938911371) (lf 6420241642551826022428) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 10403020812) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1153030365788028942) (lf 1827027) (lf 1827027)) (lf 3227943)) (node (node (lf 118207768879239) (lf 864777997390446622) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107757) (lf 1769499) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 135251071254566) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 303139) (lf 98967723868206) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1071971070926241872) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 1153022670817132582) (lf 15906726061) (lf 15906726061)) (lf 810742495423397932))) (node (node (node (lf 4764803079) (lf 7084261376612771282968) (lf 4764803079) (lf 4764803079)) (node (lf 7583686701) (lf 14227767368) (lf 7583686701) (lf 7583686701)) (node (lf 9003002017000365523092) (lf 972891877848776712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248813248) (lf 9076870055333542608976) (lf 17248813248) (lf 17248813248))) (node (node (lf 663561) (lf 7822239228152575868956) (lf 663561) (lf 663561)) (node (lf 4362543159) (lf 882790748645785614) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 130851816718356) (lf 8389369885) (lf 8389369885)) (lf 3506497)) (node (node (lf 31337759285257) (lf 6715398563727063498796) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 1130504672680280102) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 134153572876356) (lf 7047258149) (lf 7047258149)) (lf 3539325)) (node (node (lf 99517413499013) (lf 1135002771931119662) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624713357) (lf 1130538761970434152) (lf 13624713357) (lf 13624713357)) (node (lf 62129856913489) (lf 1062968270456193062) (lf 62129856913489) (lf 62129856913489)) (lf 11677491246))) (node (node (node (lf 13356032135) (lf 7896017195049270280216) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 123159530176596) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 9003083039456151584776) (lf 135804116164807) (lf 135804116164807)) (lf 3326217)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 936833944576983060) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054815) (lf 1153055654958497812) (lf 6376054815) (lf 6376054815)) (lf 3375445)) (node (node (lf 828746454143238280) (lf 7084369473998944649260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922744) (lf 138003206307896) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 17181573200) (lf 1892455) (lf 1892455)) (lf 10201096216)) (node (node (lf 15637733541) (lf 105565196386356) (lf 15637733541) (lf 15637733541)) (node (lf 44535523106831) (lf 6051198663690790535176) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576213) (lf 1153049060304551992) (lf 139104664576213) (lf 139104664576213)) (lf 100066497790006)))) (node (node (node (node (lf 1204363) (lf 116553870327875) (lf 1204363) (lf 1204363)) (node (lf 3020251173) (lf 9298023804341949300790) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 135249057988616) (lf 14430150867) (lf 14430150867)) (node (lf 135805122822326) (lf 972891882009526342) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 11610988683) (lf 9298167903037351002136) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796951) (lf 1130512367248523272) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866671256) (lf 101164599672846) (lf 123159866671256) (lf 123159866671256)) (lf 3408159)) (node (node (lf 47830836387863) (lf 8264925058224903012382) (lf 47830836387863) (lf 47830836387863)) (node (lf 1400987) (lf 16845684774) (lf 1400987) (lf 1400987)) (node (lf 1013431976714764496) (lf 1153052356557783062) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3514795)) (node (node (lf 990895282651873420) (lf 116559775957036) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 1130517868967493702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 972886382169604132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 819741998096760862))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 954868681635692608) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 7674728314962298044424) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050138345532) (lf 1153055658313941062) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95667109314694) (lf 7084333436405832597532) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 1130517865075179532) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1153035863346249742) (lf 1728715) (lf 1728715)) (lf 3375413)) (node (node (lf 100615985488007) (lf 954849988058923038) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559197) (lf 15570526312) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 14497022008) (lf 1990887) (lf 1990887)) (lf 3424633)) (node (node (lf 1400995) (lf 100067235512366) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 140751448268880) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 8781532975879558823974) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 954857689941966892))) (node (node (node (lf 2617434119) (lf 774702704026288152) (lf 2617434119) (lf 2617434119)) (node (lf 532525) (lf 16912449608) (lf 532525) (lf 532525)) (node (lf 12617996332616565440534) (lf 9002947931467330224136) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3195139) (lf 1062977069904658536) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 7822284264148849655836) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1130517865209397262) (lf 3825639449) (lf 3825639449)) (node (lf 15101304989) (lf 9002839851673342902292) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 1261038683667218440) (lf 7895990184446622285868) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953575583) (lf 936839992360697894) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 14497136710) (lf 7852564517) (lf 7852564517)) (lf 711652308504789016)) (node (node (lf 10846928735012479320070) (lf 116559910174766) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027366541) (lf 1130537662861443182) (lf 14027366541) (lf 14027366541)) (node (lf 7584194641) (lf 8707908129171172032550) (lf 7584194641) (lf 7584194641)) (lf 954862087988478004))) (node (node (node (lf 10268778631) (lf 8264961083723387158552) (lf 10268778631) (lf 10268778631)) (node (lf 93091568025198314593337380) (lf 1008923971792142422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 78074720927756) (lf 135804116066455) (lf 135804116066455)) (lf 3457297)) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (node (lf 516147) (lf 1130538756333289492) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 114359276273686) (lf 14967038111) (lf 14967038111)) (lf 3539285)) (node (node (lf 972878684850651272) (lf 100067101294636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 1130537659237564472) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 16376332404) (lf 7986864231) (lf 7986864231)) (lf 864780749122306076)) (node (node (lf 12416491657) (lf 12080185396) (lf 12416491657) (lf 12416491657)) (node (lf 100948774286038799349235726) (lf 8707529810309797806088) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664330421) (lf 972886384317087812) (lf 139104664330421) (lf 139104664330421)) (lf 954868685058244672)))) (node (node (node (node (lf 872488965) (lf 639043) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 12214452278) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 972867688592605192) (lf 1744981) (lf 1744981)) (node (lf 7986815033) (lf 9002947965552190685254) (lf 7986815033) (lf 7986815033))) (node (node (lf 11611119757) (lf 6346391615862070296604) (lf 11611119757) (lf 11611119757)) (node (lf 30239992635415) (lf 1130531058946473992) (lf 30239992635415) (lf 30239992635415)) (node (lf 778323) (lf 129751902421006) (lf 778323) (lf 778323)) (lf 3178789)) (node (node (lf 84023517546404981246148614) (lf 7084360459103108497438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575925) (lf 13154607172) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214430691536) (lf 114360215797796) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211625)) (node (node (lf 10551960982613777399830) (lf 1008900882047959084) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 126457193447558) (lf 1071965573368102982) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638249700) (lf 1153030367264423972) (lf 15638249700) (lf 15638249700)) (lf 954849988058832926))) (node (node (node (lf 13221601413) (lf 917571) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 963875880890449984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 9002893888271801679880) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445872513900345131228) (lf 1071975472529522768) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122893) (lf 783712104586002460) (lf 122893) (lf 122893)) (node (lf 9076626847213796245654) (lf 698139315632504846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 1108004265119367182) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 7895918115861830975622) (lf 116558836432926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980091061) (lf 16846323828) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 135252279214136) (lf 1925315) (lf 1925315)) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 9298023799943902789678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 138004682965102) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 8707755006783841157158) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1135001675037114412))) (node (node (node (lf 10134560903) (lf 6715398552731947221016) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1008923970718318670) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1071975467697684488) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 1108019663248212084) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 1071941932995690510) (lf 101717107974297) (lf 101717107974297)) (node (lf 2072797) (lf 1153030366190682132) (lf 2072797) (lf 2072797)) (lf 3211591)) (node (node (lf 119307280507029) (lf 95669054717996) (lf 119307280507029) (lf 119307280507029)) (node (lf 1581121) (lf 1130533259983028262) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 135253218738246) (lf 15638241477) (lf 15638241477)) (lf 83568118751256)) (node (node (lf 12282355879) (lf 123156980039726) (lf 12282355879) (lf 12282355879)) (node (lf 15906414733) (lf 140754334679156) (lf 15906414733) (lf 15906414733)) (node (lf 16577896691) (lf 972886383511781432) (lf 16577896691) (lf 16577896691)) (lf 98966986162228))) (node (node (node (lf 80396297311661228071944203) (lf 7896071238244798824472) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716973625493) (lf 15033303136) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 129751768203276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 117108257235077) (lf 6420241643651337650206) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558540946620442) (lf 1130504671606538262) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 193520556818524) (lf 17181098006) (lf 193520556818524) (lf 193520556818524)) (lf 3473751)) (node (node (lf 1302683) (lf 9298023798844391161900) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 1130512371275055172) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 134155988795496) (lf 7986798631) (lf 7986798631)) (lf 954848888547205148)) (node (node (lf 101166211170440) (lf 116560312827956) (lf 101166211170440) (lf 101166211170440)) (node (lf 53331750412361) (lf 972859992011096072) (lf 53331750412361) (lf 53331750412361)) (node (lf 1103514964915290292) (lf 972891881875308612) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 1135012670153392192))))))
set_option maxRecDepth 524288 in
private def p24782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164403183a0857f0afc18582c09eb706bc7ad4fc983623f227e6c00b000e04f27e5c007027d3f262ba805703b90e6e1be839a9f8f06c406a814b053207747e2c11f0d6219fe395867e852701a41cf428f85260c0c1474fc389a213cc28b4fc181f613742264fbf88d20e6a7dec55f0b3d051669b814f199905060a2801102813eee6c88d2904ea3352301c0d7020d17f6301852f0bf93ee600b80951d4d3ede2f485eb14713ed62b681d29f6710dc2604fb1810202827d7c5df0bf53eb62ef85690bf506ae183830109ea06aa7d5c35905713ea606b813e8a5b14ac29685c2837f06bc0148223037d3e9e2ef8ee69f4b035c0864fa3810202da7d0c0810165185e316864c8c27184c29b86169f3b16d43244ebd82fe3af426040f581ea3e720f4c1b50b2607a2793c3551e4d147e18682288a3b147c252851c8d831ce43604f9f8c0e21e27cec4dd1ce53e6e29585c29f33184430782b708f53e5e157847a832f05f40cb4f95810202d27c9c1b7041a00727c8ce8105da041a7c7c5830b813e3614d81dc9f170d541b34f898466171272fc581072b0dd41ca4ded9cbe18846f64f878b1a17027c2c37500b60e5a7c1c04d00b6312a7c0c263063937a630e8de881bb0374231841c9eff163c2e04f7d8466171a3a0c7410cd53dee2ce81db1ef31b4438e4f778022005c05a4f758c362ed27b9c3b707562a5a7b8c20b047d3dbe2118f6d8e921bce39c86f29ed70dec01c838e942b151431785e309811d1616c82d11429070e0d78f09038519763a2865d1ed31c3c27f47378e92188c32fc65f0e6d0e1e1b983869ecf1cfc36e4f65835e06fa7b1c05f00f53d8611f85c49ebf160c2cf45e18c5e17827aec3730a9a0ec41c345e18bc213027adc26f0a9e00b40e04f599eb2033405f8c9a9eb331dc0638c7a9eaf17dc3204f5581ae042274fc35b1d3d3d4e0bd834f022a067a7a8c17b06a202b40d04f4f8be617bc2a246598e2a1c5c36741a982fe06a2321c45906e31bf434c411189be190a085c10b001604421b7c37106020dba32bc0050cb2195a1d1c06d07451a1e39c868687470df423b859107453cfe2a781be88870df479f4435886a110c2604f43856e3d0a7a6c26906393d2e1be85870741374e30f8dd29e93098c15d4f47808604321cec37d07393d1620b84c08e4f1cfc3934adf95c22b7c26046d98e161b62350c7410d413d0e2ef8614873b11ac1ce4f418b0e3cda79fc46b07413cf606b8f3b80820a1c08646a988d2185232dc65b0d51022e0c1808a9e1f022405a46959e1e1a5279cc37d07393cde1be839e9e6b16342ca82409e5f0df4797469d838e0072332c69d0a02199438c4f299e521a52799c3f70cc21a6a798c5a30b813cbe2ca839e9e5b06d40f4469189ae1a42795c34103291bae3758f298ea21c3207fc10301ea0072078c0f101fe0072793c20b0489065626e81949e4b13642254f2386fa0e8a790cf110a013c7e1be859507453c360be8f0c9e1705f47854f1d8ea21baa33dc72b0cf51c9639887249e37177c2fc4f1989aa0cfc78bc62d0c853c563a086d69e271c3437cc7510df11bb6346870e8cc319843764f119d1e1c3a787c7510e851c0638b87008dfb197c37e4eff82fa3bfa786c4e11e170cdc0cb4f098db21c2c3534f07866a3b4a73dc4e11cf53c1635d87390d1d3bfe2718efe9e071b5c3a0871e9e0305fc0c180b49dff0d140cb4efd8bd20cac31a4e978b4616da05dc4d301763a5a77dc6bb0e721d2274bca5504b63a5a77cc58b0b813bde10582409deb16142cf4ef38aba17ec29b859e9ddb14ac3084ee59ae2188469b40bb9daa191c05d8a551dca3bb44fb4ef18a6e14f42e04eef8a5614b42e04eed9dda096c4c34eed866a0d9c194817905da295c44484cf1d8e038c0c58eeb8cc61d32774c08d0b4e3b4a773c58b0c213b9676a8ee3866602ec1b382e71da91cb6330872c9d670cb47594ee1866a0d9a763c3291d8d3b7e17683669dbb0ba473f4edb85860c4c1244ed98136065a76bc1b703720c7276ac5c914593b4e105822c8d571aac39f86d49da3187469b4ecf878a1302766c30504813b2e31683430b6a1912750c6291d413b2630d8d709d8f18a426785e90c693b1675583609d871b34346c7470d193b0619d820b038a3afc1ec82289d7f071419d82269d7b03740d446b98e8e1ae275dc37f0702130275cc26104f13ade20a84269d6b03842f2844c9d67133c2d486369d63098c757c20b06760c72756c179099e062a755ce8f0d993aa619e80f91ce5199e33386f908b13a9e0cb8193067a0432752c26105493a8e17281749d43133c31a4e9f82fe04a40d44e9d8aba167a74dc569071d1c6e34f86d18e7e1aaa05dc0bb0b93097452a45c78b8e14d42e440bb94aa28b41aa8255138902e605c800f0175195633286d08a53195438d85289d330b9403b812d02e93a5e4718e7b130d3a5606b801c9d2705fc0d54e91882e1132747c7470e893a3602e80b49d171b2c744c7510d293a1e046822c9d0b0d9c741c30305753a061738e7f86660d9a73ec33b045139ee0be809f0d230d040cb46638cc61a4273cc4051cef13a42804e758a7a14b41a284e31ce6065432280f90bfd06560be80fb032939ce0be81949ce305e42648323031539be0bd84eb069a067a282c3c307c1140e28284990a0539b62d283170981) (q (ReplayFast.packedGroup 6 0xe541cb821b042e0a8414f811b05fe195c1e0807e9d2b019474a50af8b02076a215c6710dde10aa79dc4411e7542b62ec859ca15701a481950538842414a854c0252125429e19b8366a13315b484c50a589ee3a4a851c6fb08a942862a7907e8e63163c398509f86a63b7284ec6cd06c1426e0128074a13301141c7509788ca117c2605095878e130233dc67b0381424e2a68386888f010c2234fd78af63f5a848c2710aae0702847c559070d42361e185a4a117098c15e50898b0e0a4a33dc67b01d5421e2ec83ab0b3942160b18f62a1070e9477e508180a61c6c7f04f0380ba0204781507f805208747b2426f805e09bc0e0507d80ae0a640ee507b88d640fa83cc26306b20af283bc4a508f941d60808e90a0e7049406f50718d421c7c2ce506f895e145a836c05b0b023f5a352c30d045919ee33d86a4a0d71104086506981f20cf42708e72a03b00c42a78ff98b3a3de638f8f15070d0fae2ba8f7887cb0f9425483ea9ebb1b447818fe5002e3d7235ac58100b608dc1f686b49e07160402d86d11ff2076a015cf03005510ee21d901c9e87164c7a1506785c60d9a832c35306d1418e27f86530e1d41861318288a0bf084c2a2505d81be007282dc44902194166270904c8c7f135431f50578d1a39c2153c2a702853bf60298efc9ef33dec2ec8f78a0ab134c1f04f5d852a050a015c02b1eb9414e2aa8388a0a304641cb504f8962146a826c3371ce5412e1ab81a4a0930d6c0d2504784ce037a822c4e10325410e27a81a6a0830354013807d0cad111e2238e9aa07f018c79c4f4b80c63d2a812c3c501153b6e1ac8edaa023347c0638c929e073c0c79f4f799ef23cfa7eecf3f0a9a00bc38f8f1507113e662b983949ef7014c8124f578aea076a79fc54d0b39397e7ed8fe48d6b1ad472f4efda07e160411a86b49dcb3bbc7af4ed99de240b2759c35b1d4f13d47494e758b063cc2736c4d703251ad637186b503b537a626484fe9ba7164c7cc4dad82fa3a9a3a8c5751ef511d62a484748a7b162c29e47479ba636b239fc6311cd91ce63188e748e673b946bb472f82d63f72395c04d1fc119b61ba866c8e2f016c80847158c3637a2385c1af1e7d1c263168f56831705e40c541a182f60682383c4e11db118e63148638837b06bc0de41c1835e07020c6c1790319063e0bc818e830f05e40c3418982f206221c2c37307090e2e1b9838a834705ec0d1419f82f6067a0cec17b0339075e0d881d6872f0dd41cb41db8362076a0ecc1b103b11c163148eb28da718a477e46358c5218d21ccc375073118de31486368d871b4c36146938da61a4a364c7170e291a2638b86888cdf1b2433746e18e161b8203fc72f00fd1ba639786e88cef1cbc33b46bb8e721aea329c7470ca519c63a886708d7f1d4435f47038e561cca002c73f0009128e38384a28d8f1c2425146718e06128a329c70509450bfe36382fe80ff19c403f40058ca60012240c63b0ac6120281fc58100b60fbc1ca500982fa402281ec58d07353f0e2428fc29fcb016c7f242c186fa0b02149c37d05253ed60d98fb4837f154c0df40dd8702037272fc05b1cbd044631681109ea313c47a84ee186aa3b821cec06d0739110e03684428d2305f434840df8302037a0c8c17d0321064e0be8192833305f40cc41d38366074a2d2c6310b49190631686408c7f18b431f426b837209aa20ec3810839069e0bf81a6835b05fc0d641a582fe0692322c62d0c893a861988ea09d97137c765503b86260c3415d5039882e11e2118c121003908ae1158305046140de2c88f36a06b018c819c58d1e6d40c61be846905813ac61ac8eb08d6b1b2435a502f894e11e2816c58b0c1d3dee0d882370ba23dea39acf790b391a0639a8680a057002405b4fb989c23ee27dfc5911f7d40a638786f18e8e1bc278fc06f1e3d3ece06c84c08a7b14f43074445888a3eca11dc1b10476076a1c4c373071107760d881dc9fdb158c7f64fd783623f5a813c43f02d6124a812c5751fc1408e0348f22a04315342b885d10b39407e2c9860e88eb17542ce446f88ea11ba7ffc06d1ffd407621984c09f8f015c7e3501b89b2113280cc587073f0df4031839e8e630df4037839e8e531cc43944fc5809e052406a82a308a63f147f250178abe3f9e21f8fe68d8b1d4436282fea02b161c7de501386760a427f0c1b11fc1404614c8fe4a01f05a4806c03500f5402e2ef8610871f0dec1c7500989ba064a803c35305720c0c1b35005850611042ff4f8d83623e32801c5a10b55400606a811e9fff161c2214ffd8a7214ec00e4ffb854e0c727fcc233016d3f6e7ed86e087bb0f741e784c088df11bc2604ff7826205d2159c2b3056a0c7239ac6c90e693fd60d8804d1f1b15fc7c64ff386e600941c44ff18b0617127f3c37b1fcd3fbe2c4859e9fdb177c31d85f88e831a3434b46d78e821b5a7f5c1b10afe0a8c0ee4fe98bbe183a7f3c043071d3f960d8858103b93f8e1bd855f071d3f8611a81da802b001c00a8569087a0e3a36ec6dd029a1cfc33480749fbf10fc0844fdd88820a0c0864fdb8e161aca7ecc58b0c3214f629e85ca88cf119c23184c09faf08dc0ed44818b6e14f42fc447f88fe12bc2404f2f80de3cba7eac4871fa7105c23e4fd18ad210f47b54e9b86f63a6a7e7c2a31f9119b62be8453072d0e86385866c8583) (ReplayFast.packedGroup 6 0x1740238b95018e2b42023c05d158a2a34560806100be011c8d28b3b02fa060c0d88aaf018e0f7c0508aa31702085468f854d153106c61ba8b3b074e0eac5c08b57160a15947b583df03623dec21f8ab50d5a41045774a8d951a2cda551c17d030608940504a9980622b62546cb3b0ab63fbc59d855b1ebe2abc546800702fa060c54c821501412a6659d8a8d000e011c54a83d907be01745518b3b02fa060c050822515312a8e25f84b5095a12ec5b08b8b175e2e7c8418ade95332a645518a910d3e1b447eb919b018e2b2a551cb81018e2b3a54ccd1f018e2b2254ac049150d2a4601885591ec92a360248b3b23260f7c5488033157e2a32548cb3b0ab63ff42cf4a8d952a2a645518a91151a0e9435a4ac195822aba024cb3b155e0f640248aaf15fa2b540bf8b5380ce3e5257ec317061e05fc12080b915ab033c56a40498092160c8d64ad9870e3c247b24abf800e0f648c9426f8ab209ba024cb3b155e012459b83b7076a46ba398c1b3007a0072024cb37155e2cec0678049004a46ba024caaf019e01248d78b3a8093033c0248aaf16761cc403483d915a91cc63988049157e2cec18b830f23523c0411f4abf8e62153455f4ac187b22cea55fcf0101862b2c57e804d0ea11cc6024837d155e01bc8d0803b01861cc47808abe8e631cc41be91a1007a1654037854d01862bf45a985710ba21c7c3918fdd0d420e8456080751e022b6256ac0c315a92d4e8108afd897e12d425684bb1e022b7a560cafd01ce0702024caaf167646c4024802507be2c7a024cb3b02fa060c02480cf07b202845608215044a1b6c8da8d1e9583424c8d740499676001c01d80491e2a424c06791ae809301240c0817f0cd61b7c03a80c3028e2c942b9839708a23c0409f8abf02922b02024c18302fe013c026804916a62b4411e80b2a36b196c38551b1955e2cec06791b107b22eba8d9c0071e0146c659d91af004a40847bcc54d1ef146be1ec83df17011cae2c0872aa35b3cc459d51ab9e4218da8d4c5a30b8b16342e24fdf80863f7a8d3c13102e546960038033232519ee2ab82750cf5468e38d8f64a34306040c181b500de00728cfc489073546762a4859ca3372ebc7eb8b56a333133c1988636a32f3a2c1b05195899e18da7efc18102fa3f7a557d193155e02fc0648ac500ba2a1a8c9caaf017e46428c7c0310ab2463c10b51919e022b128c7cf09070d41c6850854f20e12df61d583b116f93fc62d18ff0a31b06040c1837b0072007236bcffd1e6d0e1636b8384a3172c7c1d48b24a3130c1c1878366a30f1c6c0ed4ad98092012c56c84431581461678a9092a307162c79851818b1a3cc28bfc04f072d0ab615686109ffb06040c18ffca2fb160c7de4b4b8b2a0a4a57ec18102fe051c0a7814916962bf4155813ca2f713ac8a25179809a3f5a800c04b029240028bbc23715bd45d61a68360a2e714ec299859ea2e341c4385516f822e0672384c4db067e1c228b6c1df05ca081a8b5c1b7036a08fa8b4c4dd011202042608309032d459e26490cea2cb3bfc01d9132a2c704d409c801ca2c317c42fa8544a2bf0d6c27b813b0351457629b852b0bfd456e2649140a2b30d6c09481a4a2af13dc09581a6a2ab0fdc33086fea2a713dc09581a8a2a313248a086ed09fd453e20384e9229b13248a086ed0a01452e0538407034245267948502a28f15a4223838f013606628a2c1a122873ca427f5141865a023c0c64e1989d624ca700ce0118a20ea470c41e183c20afa89ac3450c814436271910ca267138c899424789c644d2121c247061a090a89fc0fb201144f60ef82bea277077c81d8240a27315840e9513789ae3aa289ac0f922670d147395131868a3bfc1ec8110a25f13cc2448516949b17a42f58a4ca2431354890512d86aa0902895c4c70da544a61aa8edea24f0ce4323821a9e2f0ce478b5105a20a1d22892c64906dd438e07090e2a2470d5476e51218c8e3c5a88fc0d90bc7178c20e511d86660daa88dc7371d413bee77d8276a16b134485a511983be090288bc261059609da88ac33706d5444e2c585c2a223131427d510f8ad6159c322510d868a3c5a885c345032944260708424a20f13cc28d51058de6109a881c1e51f55419e1a99066a2031d3c86350ff85c20d9a87ec1c504ca0a2287dc1c503fd43e6131828ca1ef15941c746bb86561aea87ac34f09de047430381a3054a1b063608698a1e7122428e50f18d261bda35dc2790d761d2431a50ef85da01dc0ba50ed8662133c2d38636a1d3071487490eb8c7608a2874c1c50515439e19a90c0a1cb105c23d50e38bca0a32870c4f30912146286fc101051943762f385e913e1436e26586d2a1b313d474f50d78672430286ac5910735434e04685a704594346278811d07263ccc0d150cf81c6062a866ce8f0da5432e1898228a193132c2f38634a18f179c75050c5820a39ca861c6f3084543061aa836ca17f10c426050bd89ae413285dc119054942d627990b4a173134428c50b785da0dba85ac4850a3105463348150a16705d4858c591073d41ae3a4865f0c4d39fe19586d301c61d34331818a8cd31a3434243c186a60b6c73f439583be08fa17fc66107ed0a8626b8196853f01b479c421b86a60b8c1b542178ab241fa08dc0d702be00ec835407f835e0dd433586690d421b447b38f651fca))) (q (ReplayFast.packedGroup 6 0xd5c19a836c9d5b22640718eac9cff133c73f4ead86522a049258f051d59499693289a2a4d3029c7f052678596289a932c25b14fd498e1aa90fea4c348e40c3525f86a60b841b4525d8b0e151292dd1e114fd482e1ad920aa4b3177c8ae8610a4af077c76d5253a4a60e5292ac24105ca494e1898b04951b2a34347525185aa0d82139c33104e5493e1338b04a49b0904742c30506cd1af60ef83571d091a2634486bca497289c44c82610bd2038c13c524983ca08fa158c2b1047d05460718150a48f158411546958d2a1b4a139c68d1d1e3ab41398ea0a48b0ca426680e90315490e366924186920d82774c331099e1a347478ee8a1a30d3c868523f8bd246da91ec52b0bf53ba65628ee90c6d1b06346818a854b047427782a50d82067a91dc55d0bf548e67828278a46f00f401d8288a46b289c919c60714f12d4e0038108848b09145a98240a4630cfc2fb84db0c89481626c83e9096e113a874cacb05ce43a4902922f9346095c5215205a40a48b61998f8aa457084404a90249d1b090412182111d191cf62b185b68d871b0c39e5229836e06d4120522780ba3e52912ce89144e251c90f8a64a447159c2db45358a6a16da910c1370266007290fc34f21193d1626c8f44a43b001c05b5201a4022eba8ebc0a323ad486e3469140a433177c77685f8a177181c85d521788361302847c699151b1a1c0aa40f39e860cf40be84e120d21c1c54680f3211d4856144856b0519438e13190e2a42703848995211865e4322796c201041201847965207a40e277a26fc4df0c893ec601f8fb0a41f3e840038fb0a41b3aac750510181ca4402905c4f7027606b2902d205049a277a22cc607082a047422c52098b261842903c255049a267a8dbd1b72195481687489a2a4070d5c76e5201850644ca8ffc64f0e113b0e7618360a3fb181c20a864389de190a334c66902b147de26691f6a3f3193c8fc51fb899a0c8c8fbc0e5031543a68748acaa20704b488150e9867647dc173836705ce0cec185830d21d20dba28fc51f06d109ee316833b04f608a425682810c8947e619d81108a7f039475b44b18a7214fc2e0436b86ae0daa045c4b10126022a8f6d1ed0d3147de8e29125148547d61988eaca24b0b9c89251f3874e310a8f8c263057147be0398156a3db1a1c0ab519b8662466a8e1c331099e470a8f5c1a900ca3a4a7d1cfa3034947a62fc828aa3cf0c4c11351e5806601ea8f1c5850c2144061988ead0d2644028f0c5bb14c9054619881511d59477e02f8142a1a70cc48694acba38a290a0e8c1d1159547761aa8e80a3b70824100806103d1476601a828ea3af044c0d651d5822606a28e9c07302b1041626e8104859b0d241668360a3373ab475080e1233547461928634a39f040414751cd838a08aa8e5c2df234d461e02b918682cb05940d451c9869a42328e3c4a7096e0fa28e2c25d14fd470e31b91c19dd62b12869ce8f0d1a0cec2678b7d158a18dc18990d28463130c7544127824e08c28dfc09f032146f6201839307ed46ee1a881a09d5f06041328eaea373133c19891b70315468605891a0a36f3bac75051b59d2602048b751b18bf20a328d7c5e50c4546b61a682d9232e2b528b1d163035146961898305062e417a8d0c0af00393af60d48ebd0285467619784cf21963bac31b519b8bca0a42079c0f30039417e76b905f063946467478ac88c2b14bc2958614a15f42bc148427b867609ea8b7c1a91d2645a603280b6a2ab005c0a1514b89c235bc1ec8196a11b029c27881a084f708a413d831c970313745c0420f841e42328a3c3491d8944d632a8360a2430d0404f822ca1c70d6c18e4f43867a3d0a868c11d09de067a567c33b038a2b3c14850cf896e0f82082c33b020a027c0cc50cb899e4502862c705099e3bac8a050af862608ba849c0f9067a0662847c33d1ce5421e1058228a1070d3c86850538aea4672820c17d22d13ff6274914a9f7315cc843402b876200aa1f5c3b107d52a360048fb88aaf155c5464fe189de45ba153c329219d036e06d82a69fbb014c7f04ac586622b127dfc031211d3ed602d90ae9eaf00bc8294f4389ba43126f6c46d1e8519b61be8fbe80b3016433645bf86ae3a9a1f9c3f30b9a15e411c85a10b7d37ae6f6861b0c3e37aa383c17d0e0d3c0619b8194957f159c55f4de9867244825d7c4e3226901160228fb4973f0d5c8a94b9589ea122c28c4b8b89920ca427f86ed22cd2e067398197010203fa5bec331099e1a34747818b21c63a825b0c4cb01ca0cc40c54b57867e04042fb828c960b077c7d54afd89c2451a577c4cd22812b7e2738de88c87190c0cf4ad9867a065256ac4ef022e067a1cac35907292b46094835b05712b3e1898303038a08a2565c33b21960a2a564c32521912b16267818c958313840cb41118b6a044255fc03d044a074a1edc3cd07b613022dec5a10b792ad6276841522aa115a557c04d1ead0e26018855907112a8e02f80d702b6050a398c18103061cc254cc4690c252a5631d85130c912a3613a81c09017005479b47358e6a076a403c2ed03fd011e0238b308daf156454c4047952a011c03191a50dad06c608a8af8809301ec0b68200808f01245438a8d16764694560804723260f7c0d88b251656201c1f79190900f06040c18807101600720d8cb7d172a0e9c5c040479582) (q (ReplayFast.packedGroup 6 0x17145ec52f183ee41ec5b7c61f16dd3e1e0fd81ed03ee1c742b38b389e7f14ac3074bdb8c6218bc0d9837b0ada15124e1cb5d05360c64188858d04822f2c11b89b28acf18c425e831b096612ac0d989c306fa159c2b68a1517b5159e318856716d240847c38b748acf0df431884bd0c5e0c6c25984ab0366159c50a85450b1a3cfc816c61f17213cfe810861f17b12f865e990211711159e2b3856b17c215d43108b6497c311d43108bd4938718c44e192f125e6171c11992f517c23be49774be18c4211d45f08b9d16fe2e8c79f85d917322e9c54a8b9697c318bc7da86b30dc23e142288be10c3e40b45c84be18c4211d42a68fb90c3e3b646c38bc3176a2f8454a8bdca5eb18b45bd80bb0c914bce2b9857516a94bc6318862f03660dec2b685450b162f6a977c61f16cd2f6e5ed8b6f16f23f4430d8b7697b718845ed861f17852f6e7e8861f17b9270e18c83110482270c5b58ba1204218845bf8ba31fa22e624e1c57313862dd423a862117a62f5c5ed8b8d1fa22efa5edc54d1f722efc5d88a9517b5270e2b985d1204216742a4854b13864bac5a88b890d6a2e145c98a951705270e2e892ef046e270a5b9cb7307aa2db2977cb651fa22d6a976cb9b170e0ea454f52eb8a9a152c5c752e98b023f7438d8a90a58b0ce4962473580b61cd2973c21f1ec94b9602982350e6b15d439a42b186260ac2971c0e5151a47da970c32f0b5246aa944c4eb098e4a2296fc0a7080e4a2a96ec2cf24814b6e27a83570351070e2ac81c2a5b30a547f252d780ba01ea7c2c5811f094b561388e06a5a70c0418183a31e3e0ae2968c4f321c94b3e2578514a59b136422441c383860e2a965cd1f1ca609c46f34b5380222d4a28fc3350a3d3c26784838aa59340a427e516386ae458a963c115069e450a962c6470c813a4626884851d2142be19d81c5215d4b0e26784fb1e223a82960c3390c8e0db286fc26305be437a95fc73723a11cee19a90668e031c0439d52bd8b0e0e6a95dc31f24a14ae627c864f0221441686d85ed22091af617086bc88b313bc22c41a3869e068a927c2e5249d2e562688b948aaf00b42ab51678652459a95bc317008e169c183822ca53f008c68f407f80b601fa7aec0651eb946ae26391aa9ba30c8c94f41d18aba074265ec28b088e0a22655cdd1195608dc65e52b5865e18d2959c32d03194a7e761818c84cb03bc132403f8abe00fa943c0a5250d3ea61a68ad480d701ac7d44e8796fa2b141898e86a37702948dd50bf8e1e1402007c00f000e0282345c4eb0d161a34744870f0342031c2804e0ba17e2f9c0678c9a9873382c61c929f18b54ac6196818aa55f0cfc32252ad849a2602955c2512553095c4af52a786160c0414552a581b20422950c1b325414a8e2718644a1c705fc871403f807e0e3a94ec3230319382e94e8e0b0752388a950c1b704514a7e1d38c44a53b0ebc1da8df6a537169c0234f799ef23cfa132c41b04c94a6609891f0a0e70b9c3264a39898e131451c4c77836631da132c26520e542fe06180c7181910e621c90be9c771bc42114c7b898e132426288ec98ef06d40ff4be39c2e38ec1d78c4e8197032c5f18c7718f541760b3816120b931de05e8c0c97c703040628be28197326c63b80cb17cd450e2759143033d4a5e27384fea52b4a5463d80c918194a5606680cf17c54a4e29b841ca523019403391f09ba308e411a8dd0a51f14dc29585f8a3d306cc0dc85430a6647a2946cac9064a3b12945c4eb069a4a262808f2903414a1e1a8917a92030b3c480514589d60d348a251b1851a177c90a91b0a50b139c22a5155801e45528cac011000e043a0d1c4ef023a068a164c3310d1a3a3c5629195011a0b22536c5eb14d94a0e08b908f15a9079609681e5057d47b67f0811723d9281e168815693f715ac2fd44b193f612c450349fb8bd227ea940c2e105ce09aa93fc065027d064604c80f703214876004921ca4fb05840d440b58012001c05a527b8b3e0802152c34f0549064e27080f70325493e091924ea23b0b9c88e51c5825e01740ba516389ee458a8dfc341237d27ee2f389fa84bf471412f41938136064a93cc3250c6d28562c88a14a4d7039c75b5267869e289a31cc32b0c711a263448278a4cb1a5c903c6b904f13e6e00480170219097e521825f21ce49aa12fc25f066e430490345a39d2e168c7cd526183d6089a13bc1c704ed48e61a1831c95a3077c1728ad0a44b17a46c84ead81d23342536c32924724912059c019002602ca311c6070c451ade26c84c1079e113a258c5eb14d90b262d3822a84ef0274113425f959649ac932825f11ee0cd4164926f144e43a4504926704c20ca42da8ecb210e17940dd8277244a1ada12fd26b24ca0cd41aa82c90c5a43a450488f7041605fc2589129063a499c44c825f01c60ca42da8ecb045a17940469260859343a4504833511ee44a444c926f144e0b24756527783be0d6477b52298a7615042e09228a4eb32dc0618c58a4e7391c3108e52a4e314ec2a085c0a4df0cd493146bb8bda132c07386ba89630cd40bf8355041618b418e8ed703be0b841ca86bd04ce3bdc05780b10b1612c4798801d038e421a87fc35321fd04461a181109dd7491477590daa4db06cc0da8200a4b7496c4ef526b93be095453f523981d248e276fc3571dbd492e13382bc9e0b) (ReplayFast.packedGroup 6 0x2ba40e686d10e3a09fc1d7828116c60324318862d25d6152430d8abb0b2e2f522a4cae9039a1b4438e827f075e01341b482810ea22d8c35980c90dc23e1422885491546184c2c582dd17c22afc55c4aa38c6218b46c38abd0b2f089491145498c6217045518bd885030da457481cd0d661b4438e827f075e2c0c3708f8508a203245b18ae90a922ba41b482dd0502184c2a5861b1f72361c1ea8bb48a932b842a48fb90a962aec55f8bd48a932eb455f8ab684ff0734368871d15d215d41b4862f0c5a152413f8597156615b41bd81b3167e152c5e0427f84fe165e5c283b520422d8c5df8b9923022ef2226c54d076a3fca13fc62f0c5a2acc1ea8319061212ac25c909907ae1134116827e8a930734368871d15d215d41b481b31606165c1bd856d17b6152459f83d516da2dbc5a8858b16e52dbe2ea8319062209045b7823713c52db631884bd063612cc2558bd5173a28545b5c61b1b0d15262a4854b17aa03245b54b3f967e0edc8564b3f8c6212f418d84b309562e5c5d98a151ee9165e1b48b03039a1b4438e86ad1e2a2ba49758597167e0edc1da8b82967f15d42ce90a90bb22e0a2cbc3691606073435983a10d5a3c540268ae925d6165c1da8ff315da107c0a384970a262d222cbc62d16fe2e3c30d8b931722144c54c82e10c9907360268ae906d2165c1db83b5075e2c0c59f81cd16ea2dfc7eb8b6c96eb0dec2ba804d03ba0a5431781b31fae2dbc5a88ee716e72e8c30d8ba496df18c425e831b096612ac5eb8ba1142a186c5ec4b3f9ef63f5c59f8ae116fe2db65a88b8c95c32b840224b3f97622e5c8558ad695c30c641848ae08b2f0da4317862d15662cfc1b48ae90b2e01345b9871f1e2a4bac5578fd70aea077414a862d0c362dbc7f985eb0bce09445b64b73a5d615d42ce8255155d2dbe3178b911dce2e325b6ca4705ce2832581c62f0c5a2aca2cbc04d1fae165c58180cf17610a061408bd516d70f7c55d4b0395d23df45574ab3850227ea2cbc04d1fae2ba47bd8bdb155e08cc0648b6b0b1a162c2cb8ad3174a2acc7e7808122d22c0a2cbcbdb15d215d40268fd70b2e1c740648b6b0b163d9c0ee8f8507ae181c55e4b6b87ae2ae22cbc04d1fae2f6c574836903f22d8c2cb858b16d5165e5b1804d1fae2f6c5b5858d0b2d2dae1ea8bd296c71754829459797b62abc11985c70b2d09fe13f804496a318c418c83110b1a2d3e8558f6095d30da40fc8b3895c30f5c1ea822c954718bc307861108a20a54583436986d2110c103436995c22c2c2218311062a2c6c2c2858305762a8c18483110b8a0da450d82cf14592a8e18a8311057606cc2b08b0f154642645a78ae917492d3e1d685c506320c2418a8bc71772405c21e83d507ae0a341168044963715842cf4b079cbe3e12570cb071616110c54f85610b3e2a3c18c8311062a16142c182bb155209045708aa4961f18c4317837d24b9057e06b815f02852bd62b6862f0c5a2bd2586c62d0c362dbc5bb843d251d2c2e2e28b7a960f110c2cc820695ff18745e68bbb15eb10f42fc4aed876a426a574c319062209045aa8ba115c30a6c566c237136d2a8e2e28ba717260ea455645c586120c442b3c62d06ce192a23bc62f23c5110e0f681f7088611dc2e28aa32162159a561cb8507622ea22b3c567062a0c4415c84b3097211ec3094567806e0c2418a9031159a15b484c8fd1087e0a340e9856715862daa2b3d031159a10fc7e892f3062a0c4415c831906120eac309845115c22dcc5b685a70acd2b863108b6515ea3f1c5864acda5e60c5418882b9159a0e9c5808b5116d218bc31686210c22184c5c7852b08a217e47e3844115d52b36979831506220ae4317862d16d62d54581861308a23f1c57686210c222e8c29584410bf12b0e3108ba2954711dc0fb8b1b0c3e2d124e1c489207d26ce4d983ab07622dfa4d9cb97074e2e0a2e2cb35006e42122b3c3d7045911de0fd8b38888707dc0f681fb06220c547c386d108ee2dc45ae8567161226cc5cd85c520622f3c15d89c3088526ce23b81fb1f0e1b440f68b5d1ece016c7da8fe51f0a3f5c1198295159a11447ec8bca8b8b07ec23b8bba8acf18c402b907d05323f5c2b781d71f122f2a23bcf871ece1b440fb81ed0c620c4418a847705722a8c2ba85c50ace2c1a3a3c591052517167bd85750b8a2bfc5618747161e0a6c7f281d9160608dc8558b0a8e8f40c4581805b1f6a3e147eb823308a23f6458545c58aea18c42b3c05720fa3f3c0ed8fd716ea2de4119911288ef07b40fb85670e3e3c5423b856f0aea1d1c97944779f0e1b4431785c51546077414a8acd1366164423b861893673d9c3688fd703ba0a540ed82330c2618c4228839713652b360fb8b1b1f0e1b447c68b44954707b458b4747862a0c440f681f707460aec1be80370c6218bc25584b903662f6c2a28b510ad607345b28f5715d22a8c0ad80d708d6416a2e2c5c507461d1a4d9d11317411d1e0f689b28b8b07b40fb85c50e8e4bbc02d861f174926ce594805b162d1d1e5b5805b169d17160f681f70b8a41ec3a3907b13662dbc5bc49b3a0f60a6c5e145c5862a0c440f681f705763e1c368863106324bc411f89b3159a3dec11b85c515c12b363188acd047217145b152f1862a0c440f681f705760c6497889b321560902978c1ed0c6208cc9788b67046e)))) (q (q (ReplayFast.packedGroup 6 0x11d67ff8afa870b2cf41518acc855f2d2415781fd089a2ca418c83110af2090430b847515362a3c1c28aa48c2f0c6418882410ada2cf2157c6311f1e2d241578b2909660c645df8311048212e423c856d0c2e2c1e53189dd0b7629ea30bc39313a208dc5ad456d8ada27122a4c059169a087c5e944778ab619242db822707b2145a157c4b3097211dc5ed82af08f62ca41bd844d17b6114423b82950b0a18c43178b0703fa0b842a486170abe12142a2800d071d2c1e5838b1697b718bc5ecc5850c1d2f5e11b895a949b00d402f815b00f527d652690dd13e92f562038e768d170d3419184c90d160632224c417090a11220c4c0e503111a761bd822d0452020434e4bcf86f60d6410582631d623abc0c192b7246e00749489248979b0c4c18282888e630dec3989192978f002c7e54bc385be41e25e0c4531aad2eee32a8bb986464b725d7c35b02520b7c8454ba98b6a48c25d3d0570e1d0b4e18f82d306c12e6e1a98b9a974b0b6c7a44ba386aa3bda5d0c32d23ed2e6e16d908a86ff486c387437b86f60dfc20948159e421c8a298c16d02c211fa1bdc8150a620dea5ccc33720cd2e5e2b8901c9727016410f8d1e96eb0c645ba4b9187560edc61a4b8f86b606a25c6c2d91ba12e1e1718ee096130ccc5844af395e6459a5c2c3351dbd2dfe5bf8b851cce18746f74b858c3618846f94b7f9be239ac30f8e6496f7364c6c1861b1b212de65d7844122652dde02385d5166d2dd602c822896e70cb4110818c9573016418c830904510df67d48e8b22e90dee55c837d06f635146aa83a71ac92dc608b8cf696df0ebc61b4669a3ee03943344b6d8cb20d825b4c4fb16cb43343874b6389b2113a5a8c0e302a92cfe2f58eb6965b49148788426961b3aac8ba4b0b868a0662584c2db20c92bde1998af696070cfc1464b0187523042152c2610596181c1524aff85d20dba57bc26305b60a32166c32505992bd613182db06a60ae2579c6ed0a052bc6051819c95d713cc23d4ae986ae4292571c62d0c952b861aa8f70957f13d426b8518957b087c5484abb843e4ba211ec23d016d2ab61ae9152954712947394539a05210920e1c0310385143e6a38d570752303a1c0c6491add0dfe40a837d155a0e041bf8b31164a0e94551438186fa2ca41d3853116710dfe29c837f07022aec55e85090a1e130255ec37d0a621b7255dc37f0702142c28884c08a7314e45518d7a955b0dec5908d53163e2ab46a34ab986fa0dec55c8d430756352255cc3a50762356229cc37d06f6354c1d28d608a6314e4298859e95670ed48f9472d85be4a622edc72d0bb52a8e5518b2b165a2ab46b74ab186ba06a2556c50f0a123aea554c68f0de61092553c5e501c246e2551c513168e144c283850d16923aea14dc4210715076614d823703b12a4e0258a9295331b447b3905103b92a5e2a7859c9527008c0a68074950b13d428c4a15981e030c64e49fb8bee437a391c32f0b52131c31b46e3866e2e0236ecd711ac60eac6ab46198aa64b9a2e5c36f06ce0ce432445c58a9e3ee22cbc4d52589164e05d85188b1f0cc476291988afb186c5da8281175115e63188f8e87df18c418c83110b82171c2c7823e80ab01541f78f988adf013c010814f00e90ab63178593055915b652585bb14a915262a483ad07522e0a2a4ca9b074a2a4a23ac3ad16591136289862d0c91110e7b98a9b075e2e5a1c2c5d3046e0fb44e6431b89560f8a0e6c23912b501660e68f2f1652016422181cd03d617145564059872207340f581ef08860c2418a805906360eb4976909917762eac21e843f051a2b8218dc1cd03de0164318862f063615bc2be8579179e2f2c30881df0b950c6e0e681ef03d601645b8804f063615ac2b68bcd170e18740128bcf17760da4228846d22fe1b74584431b839a07bc0f5805916e2013c1c8862f096612e418d8b87004a0e145e6861d179e0da4228917f0dc619bc03a8dd308da05345844385804a07340f781eb16e218bc31689fb0bf20a1c20f8af3029e0e1403a431b839a07bc0f58b710c5e18b45ed859315fe2f3a02cc1cd00b22f6c2c9831b0c42187c5e18af517b90c6e0e6805917b6164c0f58b0d16f101660e681eb16160c6c0e681eb00b211342e28bde889b013c0e6862f0c5a15ac23a82870a922bb43358f150bf2107c2264549829e05345788ae31bda187c57b44758c5e18b44fd405986362e3c02c8147029e05345c28aeb1602110479e405986362e3c1d78573009e11d402c917e88eb1b8c370866f0e4601d4064847500422ac45c48aeb050e2afa02cc451039a0ebc02c8b01205a18bc2c982b70c310166228862f00b2407c5c8431b839a07ac18d862116d10c6e0e681eb06360ebc85443698c5e407a18dc3af0ae618bc36a8f6722fe186c3108451203e2de2140c62f0a9109fe30d8b64839b2c5c13f871d0da2110c1b481cd15d22c0c553861b15522a741408295055e3f2454242818c5e2a647738a9720da2a9213fc44306d2073457485750c6212f418d84b3095618b40d9827f15260dec2b6828116062a9c2a5861b0b3a2aa454e8aad142a3dcc54d851320e62b82140c5d90baa2a6c1ea8aa084ff110c1b481cd15d209fc5538a9d0c5e186c5548aad05020e9c54b85498b2211a430742818c5e18b48108aa50c960b84773427f96060da20e6c3691606) (q (ReplayFast.packedGroup 6 0x2d320d8c013003206dc0dc831d027b06cc10f8b1080272d340db8013003606e45a482e907820ccc3ac87b1063a05fc3c6813d03612d265a68281036e06e45a48bbf06392d262998543066e17ec5ba880705da2d22403c00d0036059c083478583661f844038784969b45cc936480781c62d7a140c01905022d541b78337066614cc006801b0a8606cc4038f910bf62d345ba821f1a512d360d98da9169a33ba5afc21f198d2d56140836c969b087c5af4281803206dc0dc8281063a0a041b381b302fa14cc006801b0a862c4410f8e81100e3e445ba85fb16932d7c6684b4596921eb62f48b4485030d9463b4019808e3b5c19b83330a66003400d854300320d947c887ad0bf62d5200cc00d003249b405082808f5b0cdc199800d00360d947c88bcb0fc21eb45a691c2979714cc2a185fb03663eea5aac1b316a92d362a08533036616dc5a64807836a06cc40342818a820a042a181b318fe34e46908b4d24761eb41388d84977f0034009801902fa02848c94bb5836e06e419a92a125360c723efc7df0bd220e25d9c5b506864a823adc35706723b5a3a9c75b01d21d4a3bec0e30ef91e868ba825d0f412ec612b825d0f752eb612a87c88ee31e142d4877097570b249214b9d8a76004c79b42798bca09e25cbc34d0f4d2e4e86d8eab05a51dd607280e70ee92a2e277811715152e0e0be862d068a3b5a5c0c7e10b521f7a5bac7ad0bd21efa5b3c75b0bd21da25afc7ad0eb2038c3b84b5996b22d763e2824d0f992d6e27584f114c92d661ac922896ab3eec3ba4b4f8eca16a43b44b4d844208746904b498fc217ac4114b458bce1f5a59cc5f720e92cd60ef8f48965b26a44cb88b322022172594ca8d23e92c861ab92c0962f04741658607069e3a92589d197033d2bee0808e90851b098c16f828c95bb0e4c7144adb8b6a448256bc35d1d4d0fee276840307260fea569c40d0a052b3608b9142958f0cdc26b82a1152e39ca561ce9323d611d255bc4e70aed2a962f58426953f02340684a9d811a3afa54dd1df0016421254bd2db0bae16fa547c2d925c50ef622983bc86f713d4753837b03512a2e1a689b3a11e067a1bec2d9064a0df2407c68d1d1e47d475a86348e7b3a247a8473586460b6476191f68dc717a416a92be8daf13340748b2c83bb008c02691a303b908f6033823c8baf020401d837a8b47135427a83451ce60a848b28ea7035202041bd457d80d23ce22bbc4c509fd159e279903883b315dc0ec437b86f63a522b2c37b0dc515261bd91628a8b0dec910412786f6049a079c37b01e512e61bd91a089570dec82f447786f6469223ac37b170103c61bd80f0889b0dec8b040ff86f603fa221c37b1f250fc61bd8f4e87cf0dec2a2401d86f600721f0c64904bd0e1621f8492863710fc7a342af89964412156d0b108f506b61888b49035a0c242b342818ab616da0ccc07b006a066213fc4e9171506b65a481ad089a2cd20e6c513092906b6318862d055a0c6c1c2844303e206b415782ad08ee0c6c18c8311039a08cc120823f2156261c2b2821f17922e745af854f0bb21cd20e6c2af055a110c23b827f035a00e418d83e1039a2b7410f898684ff06b4157844308ee018402e8ac7039b031c5d58bad16b2153c2ea92e4835b0abc156844306360c642598311039a0184031805f00ba09fc0d6823f050208d41f380c70ac90f9e4a980a711fd0a061408ada839b0abc1568443007201640f8804903990a0656b83ab15a509fe5ae8b5507562d620e6c6dd08ee0c6c18c831103e207345d58bc916ba087c2eb827f21562f2c1208bd684ff2eac5e485d7043e2d7418c831115b608fc11a895a839b07c40e68b5b05023f4413f8b66839b11dc0f8803906360c6418883e7047e40cc23a81cd0956256c4e68549043e0fc456e44ab897a12cc25584b9046a45da0e6c5651762073456b43e786320c44855824107c30f841f344758bb217545d643e189660c441f04443855a0c6c15784750afa110c2d146178ae62a5a2d1cbab019e2a7a221c443130d15f618d86310c5a0e142b280cf0af30164545821f154111d615784748acb2e4c5d6447580b20fbe797820287cf12f425583e6870b15942db431b80b20c64184822707be2dd2156c2af16720e1402c83ef1a3e2e0c1568bb10ae2174480e80591a3e2e0c4d98ac3076a2a6c031816d063642848f28ab68637016468f8559006218bc31686a70db215f45d985630bf20c5620f838a855b2e0c02c8d1f0c6218b418a8a9b076a0c6c10a85a30e7a08cc5d98fbf0daa1b4455782ac86370ed402c86d71a3d0ab630d82ac862b0c6c188862d0b8e0c54299916b1d2e42ac10a89b30dad0c6e25e831a87df12f425585d916420ec423a8579101e0f8c18ac61707de0dec01983150972020482e807a8c2f01741f74579967a11dc2b883b10bb2407223ac2af16420ec42ec863108ea033c2bc8f7f154915e602c8b97151511de02c8b1288eb016410143e180f649f47d04385895612f41f042ad976a0ab45ac42c38baa1544018821f22e10abe0f98b490c620c6418882af070a0b0c226908903fa28521c2c587169d0b0e16180590c620c6418484b3062212ac31681fd08ee09041148bbf070a033c54e438580b2347c5ac8bad043e08dc2e6895a85870c64188828104820c541888fff05862c5c23a83851689) (ReplayFast.packedGroup 6 0x305c6b68d511af20e2401c80492142017434f8ca50da23f721c4cd81190601fc1d383d71aa101fe641854f0b02016c5a08b430712305c01184810da21cac5578ca50466020405b806519fa2a6403f80748903008c2a7869f0e3a3d9412d859c8713153c2c087a70d3e1b5438e859d0baa361c6c983d51aa200c454883890382085420f85eb0902363a3d3c6d11e063dec65246b58b023bf465286b51b02153c7dc87a70e3a3c0c64146b59dfa329435a8c831e061a7c36a8fbf1aa20f7c6c381fd0aa6186410f8d3f005a06f46698271088e363a35ac6b51b1616043d38d810b06463c7de8d508f4f17648384717a0321c5c8428d788e2f357c0fe8cfd1a7e1c5c35687a19e2a3efa3cec6211a7d1cde26385e90e6e1b4a3cac34525451e461c7878d87a60f1c21784c08287002c00381428f0b035414e814b023d1bb68b386ed15bd1df616a82808eeb121c59c476d869e1e320c4c4cd03110a6e017829a8ecb0ec455942b186160ac23adc4d10ee9159e24285668b472e0c2d1475386a62e92224c4d108911cf619f89fa80ab0eac02a4319861a0c62107c5af041d198e8f58ebc8c030b4485d447789da46f20e8c55b03a10c6618c84768b870d148a5910c85032db427f41b78e7a1c32006c7c5001a02cc19a81b70366089c04f83352542169c0db81b3044e023442091c30f110036006880304a218043e541b98c5a48e200dc2c52269003600688030f8a06d49388ba2801b1f140dc835f0502170c0db81b30eb6133c00685a723321d343318ac5011a089c19d87e5054e09743b2400d836e06141af8109001a006c0d9822b1cfa023408387e5158a1a4c3a78ea10bca19447dd45c3836e06cc2e1878883731f141af81b903661d4c140878906461d6c16486cd169a0b145d5825d0f422b443f7475b84ba20e23a9c1b70366170e1a0809f044d0a2e02b8fd71b163f3c6be40b3851602cc401428b84ba20f2059c0b30c5a004c1aa8bb481670a2c3d3828b0f9a150429d85c3016606d40528c95046e3282300c25d1759163e73d801281bb10bc06e428197660a02145c17f0c5a1d6a144c16102da11f2117c109106508863fe828906661eca0d8c7e5003600340878789168a14cc2a186011d5a209a084c00d003608bc11081b1090a04241458753090a2d1429985430bf23342145c22f036212143b641b18f12163c420877d05160d7c144830103611df64208221045e1e24299800d0036150c3be88410b1e1ff43c4458f9082088411787890a66003400d85430efa1e24117822110821e142c784f30eda105c23e8349172e04ec3f9476d844214cc006801b0a8604242fc876d04ae2cb23c2c2c506460d843ca86cd0bca1a348fa80e11d221e122c7c841044208bc3c48533001a006c2a1858f0efb17ec0838e910f59163e29d854305ba1842145c221045e1e24299800d0036150c2fd81071d221eb44204221845e1e2429d854304420a2c16f858f0c2212245ce85668b1f08bc110878905160b7c2c782c5064614cc2a185f90efa208c26783610d9a1a340c580e10eda095c3db477d8a66150c2fc822f04421e2414582df0b1e0b1419184cd06c21b34346818b01c21db43be82570f7d1df63c4822f04420a2c16282df251a163e1a391530ef90a2e16285330a8617ec1458b450646163c4118795068e0d348a9879c8b1f0c8c2c787e1248a29b434682f72139163e19187951dd60d1c1a691530f210a2e24484f31d2205745ce90e4844314cc2a1828b0bf608bc3c4882b108208842c791b901c23a443eb8eeb0fc91f5e16a87d68b1f1e24117828b108214cc2a185fb09e606cc5a284d1082e112474880e123ea1a4c3a791990b4e095c5ba822b25420c1c18483dc8443133c19181b306c21e542c78dd10d9a08841648b7490570d1c1a691530f4d0a2e3c4828b1081201e16486968ffb0cec14447ad8f5a1d4c8dc476d837206cc809460f882a1b5a148c2dd166906c60da81b7036249c4120428b907a09641488289837206cc1458aa705110a4619d87c4845f1e2414885430a76183c420822f036a06e40d982c505b20b5415d876d0ffa1f92117c4cf036e06cc12b87c5100e1a347478ac523321b4c04685a7045e1f92403c323036a06e4366917506c21e9c1a390d905761db473f82dd0fc90a462a1853b0c1e1e2419181b90366210441787f3100e133c1a48607177237442c787950d9a17942f4868d0fca47d4070829106761f141118d26900f0b3c3f9422f867608ba3fec301051204048f447df864a0b5458686d28fb7131c3d587c99e224a5a3ddc221043e31e235dcb9305ee1aea3d8c4eb1ea51eae26391d08f2b48341b0478d823a47f23c2c32306c21b34346876d23f6209a3c0cc631a1e0524673477d869a0d243ca477589e6121428a477189d61d8626384fe8eb320ac3ed882d098e17a48e847538eb21d4c3b047598eea1df43eb436589c62c2a140cbb10ffa096c3d941b183621eac3e482590f9506c60d887b304a61eea0d8c24b049e1ff2009c01306aa2d7209ec4eb2375006621783dc802706b400981b703720ce418e84ad008e169c322853b1d3a004c0db81b906720c7400c8b770f75006609e8046802714cc2a1801905022d3400981b106660cdc1b287590bf6201c3c28b4f19de2e0407187710f011e164038b670f0a16a43ef475985da))) (q (q (ReplayFast.packedGroup 6 0x14cc2a181b30fa217ec2f48d251902087400641b19006076c29d8533036a06cc93d8789106a0c8c17582c50a66150c26483610d9a1b3c3468e8f0d9239c494b80e1016617ec0d88759042f105c243901a83db181c00041db839a2d640ed83490fe5076e0098802839b085400641c9898e2f520b2c41125c105362638f2121b501fe744813c80ab0d7427a8165157d013620b848508f901260e49086805b081c01b8200805718ac3044001809a36040168d5100020ed460b83b11ada0e9c6af90351b1600ac6bc807f1a7e012469385d100aa1abc39486211b26363c54a8d8703da34bc11b85bc80ab01346c0802d1aa200041da8c17074e357c0248d27206a35e402a846b19fa0a2c0f68d2e80ab01346c0802d1aa200041da8c17074e40fc6af404980fe34fc000802d1aa201346c083a71abe00ac6bc83b5182e01240b1816919fa334c7ad869f0da241f402a4049800200b46a8804d1b020e9c6af83b5182e018c8f28c83009a36040168d5100020e9c0248d5e80ff01346c0802d1aa200041da8c17074e357c0318d7902da479464181f71a4e01260248d2f0b2a02fc1498ca4809f2a8c0d4402b809a36042ba8054800301346c0802d1aa2000460b8025230a1c7c36f866b005a35440008c17009a36042a690210186362c65290ab1abe013c2b98fb91af20e5c5768d6d08a2051c0e640019af20004697802b1abe01346c08573005a35440f68d270586361c0f88d3f0c42363c6c987a10e3e171454a8d6c80570154000c0011abe00ac6b684131b26144c6bc402b809a36042ba802d1aa215347dc85d90e3a00ac3d38c82800301fc0008ca480ff00b46a8804d1b02153402987510e5500060268d810aea00b46a8854d2156362c3a885d100023fe203ac1631535013602683eb182d01360ed8d2f047a08ac0ed8d2f009a00b46a8802500fe349c14c82170d5a1acc78a83a100ea35e40a3814f029a334c67e80d71e76363c2aa8386853300b414c8d50842f076c697804d005a354401282170daa1b6c7b3866f00ea35e40a3814d071233f47ff8d5f1f0a11447ae4217842e076c6978fb5046612046c38ff122f2362a240c02d1aa200942a8838680ff01fc0edc02d1aa207d460b81db05330ea410bc5591abd076e0ed8cd3005a35440f78d2703ea305c0f98d3f036a032464182170f4219aa10bc0c31526085a0edc02d1aa207d460b81f31a7e07bc693826f0d4e0e840618ca509020ea42b741cd839a364a016c02d03b6360480b8d78847b0124693421799fa175c65241db805a111c6c78621005a076c6939099087e35e20edcd3f005a111c6c7854b0086076c0248d2f03e2305c0118d79087e43dc6c386190baa087c35186a10e4a1c7c2d585230b39076e03f81f1182e0ebc33d407f809234ba02acf2f1a5d00b610b8d8103b635e47e88d8f005a349c0fb879c805b015465282171b02334c03f802d1b0e08f438f86a121420f7c641423d982e01246978d810c2e357c14c80c90ba2320c6c580810479185e0248b4b1a5d00b660b80491a5e360401685d50c321a8438f82991696357a14cc3af0c2d01fe0248d2f1b0201fc0f88d3e80ab0a6469382171b02334c01680491a5e02fc64180550cf73cbc6af405587be361c30c869f1ece01541eb8d6c8533030c60b81ed0186305c05182171b0234bc11a8f7b0d661b8414c8d5f00aa19ea14cc39f0b1a090c0fb8299073a35e214ccd3f1a5e085c6c08cd319fa0afc0a582990c42217c6c78fd102e519ee6b683d7017e320a1f5c1f51a5e01240fd8d26845707e469f4217842e349c0fd81db982e076c0678d6c842f012469782171ada0f5c64181f50192305a10bc0491a5e07d40678c1680ff35e47e886211b1d012610b8d510456305c03f8d5f203200e403181bb03aa01246bc4217842e0fac6b64217842e329403f8d5f0cf642ac6c5467b8456305c2bd85d30cf6463c6418033203a1c5c6c0467b80fe357c1158c1700c60ec433d43eb842e3294018822b182e01fc6af9089206a36041f5870b0d3e1b441458cfd20f635e21f5c21f043a1ad210bc22b182e00c403f8d5f00c6085c6b683eb0cf73d046c042178456305c10b8c8300a601fc6af90351b163f5c35686a10c3219ea10bc0530456305c03f8d5f042e1a7c3688fd70e5740d46c5422b80fe357c1158d810ab342241c4c0c3194908ae1c48d510ab2013403f8d5f0aea0ed4161822b0ea2361c11991a91b150e26026807f1abe0e246c0872b1fae3dec6c590ab19491cae01186ad0d42428430c8c8307be361a240d0891abd0e2603f90151abd08ae2ba83b5155e1b44240407f845601fc60b83ad075235b46a881db87ae1eb203fc22b00fe160402d83891aa200c42ac83a51ada35e40fe8d3f03b61ab4350907f0c321ad6641867b87b2361a0edc1db1fba41f41198ca519fa01748159084871301fc2af8039071e107c6bc908503fa3f4480b8cfd1a7e363c669802d01aa052c33d422b8b02016c0dd872b182e1ad46b683891aa20f541eb8d870456320c3dd81bf0d3e1b440ed825513051cae0678d6d0e561eb60648c828e570f5c6a8838987121b547df43898b02016c3688fd703b63df46c5407f9b021cac1c48c17019e032403f8d6c8713360439585810d6a35b41c490710baa361c1ea918f1aa11cae6c08581037607541d783ab074e) (ReplayFast.packedGroup 6 0xdcc1bc837508ae0fd437d86290de2210c2a0842288571ea425184ed02560dd41bb85bf25b6028c0898ab5103d0eee251842b09da191c095881310861e2c41f90c707761522215c4ed0256061426b904d01c2150c2b2856f02f613bc215454389da191c42144a39026207c200883e890318a4302848087773a3c373412b825620142a188290f160dcc1dd857509161dbc25188430c8e165c3848441087a1f9c0718cc88aeb05e440982ff10621474323883f103e210c31486c68777204c17f883109a20eec3b7848b0946210c3239127150a184c3fa87a9103e181c08e8add053e3432251c2ff1062204c0bc8629099e20fc35a881e87770eec329881287770bfc0a383fd0a0e0eec3728f1d07720a5434e881f09461ea21ddc81307fa0eea240c37906ea12022a1c565105206147808f430aea191c41f88430ade1dbc40987e705ae166c2f484ef0a861c0431345759e020cdc26b818506ea0ddc2ba85190a3a15bc3b784e507fa150c40f86ff0cc20fdc05690c10f9d15d67a18f0109ae41340c282ff06e60dd42208b79087e15bc3b787e71086045c2f48d03053e37ea2b2c2ff1061153632381108a930dcc1ba861685ff16f424282ff101a152420188168a9316f424282ff09da20842a488250c8e04442a645498b7a121417f880d104212243b183bb0dce3a3c34685490efe39ec2a6c25b0f71152631987630b560a9c8fa8ac522823a848cc87d901c202343dc84298bca169c85742ff85fe15d417f84290dea1ba42de84890a9220443b5854d0775152637b86930dea1ba417f84ed0b7a122432381110a922e843da8565077515261b983750eba1d9c20786168853133427685bd09120dcc1bc8425084603942f285970ed50bfe17f84ed0b7a12243aa877908520eec37386f10a8a1e1c32385490222096c3b9454586e60de42a2442985fe1de4201877a85ff134c27684f305fe10a41fe851b0c8e20442a6c40f107510a617f84ed09a6413407082990b7a12241b983790a9a109421484990bca165c3d288110ed617ac1dd87e30dca3a241e08f530fe1153627685bd09121bbc37a8f1d0dd21534323881107761daa2a6c4ed0532134c279851b226220743d284a389e2153217fc4ed09a641340708e7b053216f4244837306f2132c21286f50de61ba43a4864505fe17141dd817b09450bfe265879b02f60bfc4044645a42215963de840f0f690bfe1bc837506ee159405384f105f60bfa2e2c3bb0ead16f641f88130b360dcc1ba86448b1f1354323851889db04ac40243f586f20dd42c7412b825620fa1dcc5bd106104ae40f86bb0f160ee409588290b8a1dbc12987cf155a19ba095c4f310261214337865302561dba1dcc81308020de41ba8377106213b41dc86e51e3a1be41fb83f508ae115412980a30b72044c30286070f9e495c3fa46c7899e1ad235dce7b107e09643e346b586f20ddc1dc84ed0ce21b922c9c4d30b250ee61b983750b3610041dc404d89e60132078c0f1003a0e3422546b3823a43441b884568cdf207c40984030cdd1abe0d684c08d3b1dbc40f87f51026457c1ad883109da0de41ba837707761b9478e86f907ee475c22b4653828e194a33dc7a50aca2072337c7a9103e0d342b2412ba2ae04ac7ea84170e8e11ea335c37306f2436c2f68f6e8ca70dcc1ba8073181e351c3158d568acb029c2b244818902428a1ddc37306ea01cc1dd46459a8e35c480a8d568c5700e4310c06300f5185e2cd83b88bb7442473945d78bd61b5a2e2c37306f213340728aa923f516f63fa85b78c2607b22d6c2cf251916ae26784cd1049163e24086fb08ad15d6267837306f2431c2f38f6e8adf15bc3d4457389ea135c28d456f85321e2a2b2c37506ee13c479981a08ab30c948ba455195ee1fd2215c62906e60de41bb84cb0bce10aa2a6c37506ee029c1fb42ff85fe1b1a251c4a309e21d7a2a5c37306f2179c2658f6f1591128e26584a28a930dcc2cb85e50852038485e87828a8b179c265842289470dcc1bc83770c52179c86184a28a870de41ba811708ad15062f28596885b0ccc7c044298852126c216453b8a7602a4052893a8a772734053891883bb0a8c0ee453385aa1aea291c263160512e61e38fb31e8d12061bb83790ca511f61ac913a88eb0cc48d5444d8b5a04221ffd0db055e1d3424f86c90aed0fc616782d1059621aa1f5c325228e47421f3c4d50c890e8627a821d03510e5e2b68d8c8713176c3a54387870e0e2442480e9110d0e2607180e711c10e1e462886d01ca27c20ebc23500a6075a006c00d0bad0dee006837a86c3003454b42c3801a2b0a14cc00d158d0a2e0068bce847b003434e422f801a1592115c00d0a9108860068b0e843b00342a24127801a049a079c00d01e5076e00684b8839b003423a41b5801a4632078c00d01e106ce006844c81ff003407f41b1801a0fc2084c00d07cd0076006801c80af015c7f540b3894a06a2009c4c709d20ffc5b4400d8026163c2a085331cf602cc2db864b03663624694821f0019004e08481cd002504263c480b31006076c0d881090c9a06cc694800d043a087c8e1822f0ed213245c641098212200a0d8c1b1036a04260598108836b02cc3bb81b30ffe0cc40da808d158a1a4c3a78ec71d4243243f285e50fee0bac8e741b58ffe06cc0da82eb04421eec8ce41b58ffe)) (q (ReplayFast.packedGroup 6 0x49a0bcd0c91e2215da095c40525c102ce1a88405015a4a22015c20b15b5000e17f83bb000600ac40288290a96210c26e87e701660bfc264837306f215dc0d281cd0e1e038416282cf0de21fd4291842280070dd44188417000613dc179829d016600ac402832305fe13240bc837906ee418c27f81cd02560bec17e871886eb0bcc14e80b30056201419182ff099205e41bc8377252e418c0e6871905f60b6417ec2cf0caa149c3b742f58cb24b72179c3bb05fd0a7642182ff077618a405982ff099205e42a0400380061ea2144cbbb0e3100ae01580030f522e7c1f580b305fe13240bc837906ea0ddc1dc906322b215f4593402b85fe02cc264837906ee00ac421862902f20eec831402b81660bfc3b7802b105203941dd81a48057000c3d482ff005613dc20b83bb0257136c00187a902fe18b405982ff099205e41bc837709fe418c5c5870f05ea1f9c346818b246217dc07083db089d00ae05982ff099205e41bc837707d620c427f906317161c3438782fb05ea0bf43f386bf0d1a062c2fb860101c21542001c00305fe02cc26488430c521092001c2ff09d602cc26482f30006109427f82fb05ea1c3438791431d121a340c580e10056121c3b782a71ea6052c3f387f5039a17dc57b8804805702cc17f84c916661092001c0b305fe1324015800305ea1092015c0b305fe132417d842480070bcc17f84eb016613240958375084a13fc8bd91430e1e1a340c6818b16662c9c232846908be125c2288b4300062c6414480bd1511000e0018525053a1e14340802a85e714e427e82f28a47179429142f385fe2014179883089fb0bfc27585390166132421282fb2286044c27f870d0df20de41ba883109fa4a1430288290fea13745cd87e68a7302cc17f84c90a7210940958495166514e617f84eb0166132429c85430ff6073416782d50fda1cf43ee45438a720bfc27584fd0166132421282fb05ea4a5c38c86550a4f20143fa92510a4d14e617f84eb106213f429087f48a4f1cf43f345218672419a1f5c3eb05fd13b616d922c89bb02cc1bc85d689470c8c08e84ef1625123e07182d71d7100361ab84f7001a2ba2240c079249e01dc00e42c3863e4b72079c34505862bf4079836488af04bc77f809b812a026c00e43f78aba156c3ca43eb89ce0fda17ccb6509fd0b0e021844721ee1e520d2c37306f2131429c857681e70f7c3ca40b3825620dc3c580b301e60b0c42181a5090220120d2c2f90f5213b440f80a703490be627b8ae906ae3bfc899800d801a06a2161c0b3106106960d286610e26140a079c83105fe0be43d484f7098e0fac40282c306ae20a48f5866b01e61f9a1f5c54b07d620a47a187e687d7131c29385250a4217a437182d50da60fac304825d0e921d34381865f0d921c843138503081a1672212c37906ee05ec275906287ef13a440c43bb89d2207a17cc4eb084906961ba837709d20fda059c78b01660be417f84e7034a0eec212c17b08ad0eee0d2819b07763c0417f8801069a2074203867a834b210c1dd8f2b1e020bfc27384510c52131c0d2879904ae1e3a0d2c195032644fc1808095024e13740d243bb90520bfc273848f0946131c27384e106e60de41ba83771cf641a40c9854307761f4c3c9904d1e16038404a84250fa9150e263866b04ae1eba251c7a5104a39ec3e084a304ae2002251c193098a13841b9837906ea0ddc8268f0b01c2025440e8425884a049c20386ef20963c7405183f6891f0bfc24784a3104913f61bc83750d65128e262817b09ce150c17d84a30e1a3a24846881c8947128c27e4543898a139c2a0c37906ee418a247c17b09ce115e1bb83790c52131c831442b86ba076c0d243bb899619aa17cc0b305f23c0489980e105fe139c1b983791052131421286f10e1e13b488842f9825620dc40282f905e70bcc41442f9a21602ca179c4e706e60de4262857708560734387861d1c7502ce3b780b30f1507361bc837709fe0be438682f505e619c2059c457022e0bfc27383bb08a202cc402848f10521ea408c811310861fd40e69048891f0dcc1bc83770c52131c192906305f2123c58e8b2f029610fc57244dd86f20dd41bb90630afa2c8a0e6c345226607340348540899b131c3e486d28903097441f43f58bca3b2a17cc37906ee0a0417c82fb20c502ce19b8117022602cc73984dd07ea1e7a059c113022e120419b810300761e7c0cb8357016512060898117066e0464273848120961e7c3cb84dd01ea3c2c04a801d0a861334281454386f20dd438686f9250a181417081e089030dd41bb80a30a8608bc40b84070902140a2a1c113002201a40338541021a2bd43f5454186e60dd46a1843f1aad115e17f84e706ea0de422b86fd0e22140c276c411080e206a266c4110f45128e203881c81ff03fc80442c3866e0d5c161448f8256123c59743f586ae02cc82643bb8f160eec421812b07ea20da240c6eb07ed10ae1bc8375250a3c4c55b43f589ce15dc38786f10a890eee1b9837909c60d1417f84e7098a176c3788f6885ff20dc095c2ff10620fd41dd84a309da04ac1ba837710261e2c2b78337103e029c8418ab50fea045c10d876e87eb159421584ef07ea120408b876e890313b421584ef07ea04743fa8353022604ac266817907760b8c10d91270606210c24082bc87eb04ac266817909da) (ReplayFast.packedGroup 6 0x17c0318f9108fe1b7480d85c51f4e15b46b446e389921b8626288ee8caf195c36fc4f90825195e73d82f305ce0bb432b46bf8dbe029435f46df927a02a448e46d79e0a0bca363cca70d8e35ba366c06700ba081a0a2c145181d1b1e208853a8b5f33346bb84211a8d119623285ae8d7f029c4e846399df618e2335c66b1b0506de0db8e7889b7136c3ba46658d7e199449546bf814e02a448946bb894e433a35acfcd1ea901b620b847900da3f4a359d2df11d11a7624f85768d2b161c23f468b84ba1a0612889e28cf7094445f46719cf623a2066c4c9019919be26384c911b919ae1d38d608ccb02944dc46638bd227fa179c4f908261714179465984a2275232bc10b199a358c20683868ca7194c32b83a71601195e6ac83b51815194e6a18d49075e3022322c181242d189e01c804302e104be0978097003918961a692ba8c3b094412e886487e318941f8861c8c4b0fc416c82d510d1187643a82d713cd18267db89ed0bce27aa2d9c4a720ed16be2d985af021104be097801c8c0328d405489c0884f179c21345db9c021d945b78df487ff039c1ff45c58822101c53445bd97aa28d2097c4432049026609785bc8127024c04c41db84ce06e209ac4f706ba3a4c0d4813503b5170e09790ee8b7b049400e45ab8b76223a2d1d0b11fa50e86045811100fd022e03f84230c8e29e404585430921022e03f84230c8e29e4211808b00fe0e842cec33922510e86045820b08463b841aa807f0c8e150c1d085b504f50e861d088f5140a2bcc44a456f979a43ac147426984d22f62227c011000e04321d0c44f074229da294d1310a39108e2118a7a8a4b0bdc536442384ba29021ddc35d0b45026604c801c8743102452f43738c9e170a179c64f1add01fe53e807f133a096c53d41c786b2446203fc52900fe0cd4894808b93ba095453d407f8a4a01fc294808b148209744a1834d1cf623c417984cf0d2e201c74781c506e5022e56b84f506ba06a40578127038e022c86c8a41064a097451188f1059e2eaa0c8c261059629b203fca790a520eec0c8807f0846073619b912880ff01fc4cc824d13b101fe2b7807f06ae3a040e683a1117915be19b8edf00fd08760e689db04b6255a0e6c255049a266a0c8ca791cf60eec29481cd22460cd4531821d0321073673d83bb0a522e144a289dd11ea04f42b781cd0d2d09ce192827322e90eee2ce8a4104ba29dc4a184c725be29820c8c4c711ca0eec7888bd481170d7410583410322013c21581db024e022c749404f824203b4027459d8a5214942d5859d1cf6290412e8a7711e216f40e48a608b7b0c9438787191dd21954181833b15a2280c5118273248116ae12b825b147d16764bd825d133515d6194818c8acb134c28586ae83230d040c8452381363c32211c4c706aa3b74291870f0d1a3a3c1dd90cb084502562708f0d0326413404a80ed024e10aa1d0c957247e26b203fc07f122a255c275832f02f2274c7809151117901fe26385750aca0e8403f457591ea41a42b7c4c7128a281434a813c8aa31a3474343a1880e0e844c585510279159627583a080ff14048a6870d00fe24222a8c74122b5152e19781788a8b13ac332813c8a830b44680452994fa021c12e8a7a88cb18bc7a642f394c242344a1400585e60e3a001c00300090de60018528859b000c32b4087912a150c52082cd11ea0de4043442d8b3618921bcca7b08ca10b419a8ee90d2e25142a28e7f06f111961aa854121ce152c88e84648a9739fc862911d12cd15062a091dd08c915060d692db053e16fc058817f06aa43142a0854b13391506528814300f606b427a84d300e6103c60685130a81152e1aa833504163fec77045418286198c03d83c70a1d10b6862899c810f23d4166808701722c1c2e38541122a09544a1408782fe13d41ab85bf25b645bc004808722aa171c5838b3d085a11943018ccf01c609544d64549866643022a2ca25243e298a2a1ca7b1cf6096c4ce45419942029405389c88a4f354c27ec5131a8d109619e82a086eb133c15342cd94f2225453e852706ea109412b84fd133a0d74263817f0682082c291870f0e323a3c32a9279059a169c7698ab9144a026418e839504ce076a212c425148114e60ed922a8a4f29f4212852710fe212c12888631116453c0e488590e1e3a3c7748ec7067621ba293ca7d084a124447a852514c60724387868d1dd2459c19d8a048a4b13f4520452397aa298a27ec25113b9124624888f4884b109453c44dda466000210ecee90e1e072207acf0d0e0e03d404a821d08551246531914f1339119673f8a02877f0efc1fc442594fa0dd4212844f880e298a212c4c70a060fac38790cd1409108e369896687d70d5c740437789d2298a1bac37506ee224c51e894121d228041a682d30d963a248468a5e86ef29f4263894506ee4b7c531437786ea2902066c68b017e0334945437594f20dd44a2889506ee29f21ddc6d3118d0ee6774870e87432454126890886eb251453e89dd06ea04f21bcc4ed14090dde26392c70ee2289438782e11d1e1b4c9168a0486eb3a24386877086e71b4c50142f9898e0be217fcb9b00d61d4a17ec35d15ae06a409081da8543135c1508e7300760d6c1d080811d4d0bee1a982e1214d0bce005841c853b12446bd41cd838a0b220d2d13301da3bfc8b2842b012a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc4264832315be45143a8870f02261a3405f818e8f331e6436586cf1d121b248688adf1169201e12c89569007033445d876d11691e6e08e87a08deb244c48d8915048e22842648adf0e1e1a34738929d01c2023437a879a900320040328802900b0b7c098860d057e165423f480189f247e44f189c104b2257a3ccc79917721fc2095c12b135d1fee40092688cbb26fc263865d0ff5200e4df89e104b225723fdc9bd0e4625423ccc799136104ae08287fb025520067948bd48fff3ff44e747a5822e1e923fdc91d0fee1fec3fec06507821f3a3fdc4eb0fd51fde73d87f592be1fce12d89e28fe322bc12c88be8f3326d412c894e8ca31afc64e449588a60002095c4f906ca01940958651092904ae27c80650f3104160958105135e0fac4e047ef866a497a3f6d14f138d1fae460915112bd1f9e29b923c8fcb184c000860713d104ae095825514151f8e7d2844f1f451f8690e92d68e3f101c05483f8825704ac08292030e3d1f7627391510f991c7e27c871e825704ac3e987d99cf61d7a3ebc5bb1469065e12688b2801b1384826800d032d1f4e12a88fa825704143e9812b0fae13a426484f907d647fc27f870f0d1a28ec5d091f9130104ae3e9810502551f5e1f5888482570fac27484c9148e0cc427f870f0d1a3a3c5628637011a169c522812b239a26023eac60714551f4e08283eb146910a656291f50c6a18dc04680e108511f46206914c8f9f184c00089b70c0e27723e6c99d0c0e25da3e5c25311f11f2627488e88ee3092c12989a4841b0834812410584a226bc128810525520d7c95c410584a24aa41d084e70ee223044f2832502f204144eb477186762b7c38787190caa2ee44f289b7038a1dc23e3c40711d11bae2298d60892b13e424a46c389061c3a1fdcbd50dd60fea101c3250405188e58b86c30c4503c626c80f08247048c92547c58606037a3e0c007020d063e0c780e10f791efe0ba828302e1078e17281e32075199e07181550cce0a9a341d1e113bd199e33386828427084c77c44dd8c261374513445983ce3fa21b8c2d9151500f61a284e3221e00f20d1c45906e2068a3dec48d02e503be07780fd00391bd60e282eb0de9128e16784a28f7710542eb47b989aa191c28d4427882a109a0e7c1cf00391c863dc872111011ee6129824f10a91ede198880e8f6b02d496b47a78f4e0e6a3d9c64721ad1ebe0008ec91aed174e2e98d7c8f5b13cc79147a78afa1e9a0edc20b06b2076a2d5c5ab10cd1ea6423887d01d221aa3d3c58d1e5e090a3cfc2550c3a21822acc2c50ab10a9e3cf82a68ccf126c33347a58f42126c96347378c0e1cda3d1c4c724f11e861a786070c851e7e0718a8c8f3b28441c98a0e8f37246412c88fe8ee3098c3b842d386960b4a14ec4f905391dc6747868d2335084610887708f33193c384829c8f2f197c8d74495892a35ea3c9c11702ad1c7e2e3871e8f1f16dc50f478b878227e23c4c5b712510b462f282d08f0f184c3c2c1ed14311e0e30389288eff046408b89288ef70c2c5be437789ce0dda3bcc35115991d6619184c909d60d3427f82810eb2450a3bbc41122990dfe1bf85028eeb474c516477389d228d2102c1df04091dbe0ef83950486084c3b7903a8563077c89e82bb02262bc4158477186b23e02101c3211351011602282028edf18342e0476ba0d61b4a3aed2070e1d08de3ae8239046e32a23b4cd69046e34aa3b3c8e91ea222b23b1c2d716a11d7e1268255134d1d766e4823519691d660a58ba689470d3c251448f8652123a3abc33b21f904ae274812a810f18cc0434457824a115a1d0c06507411556105839485230d64148429b8aaa0a6a3aac34d16250b4616886228ea30d348a1428b86760a2a3a5c34b069a24723a4c4c7064a0a023a0c4c906460a02395c4e912791ca627591491ea51c86125885a8e3f193c6c68a350b76291238ec0e513d50d9695592ad138100f60e98041007a0d9236bc201040e00dc03d44839d1e120a363c58708f115466f58e58890743b42a841dd8afe0772032c2f300ca439c24146119fb63ed22b8cc591a1205246714483890602e403284f908261b1a241c0650dad0e66308847e86c742842b88237230d09ee2c0839884d7186c72941eba4ea033c0638bec83731c6c30c413585da081a032c2f306c649bc179836309f23e74783809d1dc204d47ce8f0704160d541228335045219247788eef1d9609ec77385ff03d6105c5708f771f2a09ac0348065037212d424146fb83ce1bea135c35504160cd41358ef10e2f2e8c12292608e1709dc09a47038ab6491a189c31301be110a380c52f1dd917462e88d6886c70bcc19a836306ce0d5c37fc0b909f2104c2e286bf19351bee30682be8c23106430846f7838a1bd65e68ebe8ddf105c37986ef00f51bce01c803508951bbe02f806321c915be0e2856e8caf3cbc85882be8bab081c58d81fe8adb081c0ff85611ebd0f7e0618c9886c713e420982f305da08541b185c50172326c7ac8e0b0a7607f40f881f70066359403d85d500c6359c1ef865686c715b4179836309ee2ba40d491b5243a421494a46e7888608f2372cca30186305232bcc9b1a56347c6aa92e91a8915b627c841305e60d8c176856d243a02e427b91eb236a01ec94a456d8cae105c73d82f306c60b841768f591c1602740fe807b0022) (q (ReplayFast.packedGroup 6 0xcf41758203125200dc013817904a605ec19e801b01f20bac101834904ae243c48389012519094e0bc8037003605ec891853f126105e60bd91dd02f213e4326848d1af505e60bc825704a6006c14b80270462477427584ff0e1a1c3c7448e8f05e1094e14691dd14320d3c8ee8ffd146905e60bd817923ba2602101c26323620a420bcc4eb132e26a410181788433098c582417b8036091c013c0370432009c488407d80d622c2013c219116608640bd833f05720c8c27584c909fe1c6432a9175058a1c3c3468e71253a009c8a2807d0e1a3a2473780d501c2044c028801b028e0a24166845104a625da166c11f0cfa1f0c16642b984321b044c0428d80360cfc16f862d02de0a342f88263242a4184881835902621bec39884aa84330ae401b821904b2252a15cc219050300dc00d91231265094e1318359051a2f0c22c82b884330bd4129821911dd094e17a825909920d3419084eb228a0a048a180a302260b3c1298a2885eb1eac00d912311bd0a5e1ac86f4843313141a6832109d613fc8a2828122861c6412c80a3058a044c32a925325ba28a20bdc03702f608644838037121e130c01b8325113d0866321817b82f600dc10c8297127e4644387872b0aed0a5e00d9123043205ec01b853e843305ec01b894c82f731ec00d82f50e42448c19784eb02f605e446b417b89d613fc3878e8f065e18dc95a86290e1a3a240bd834d228a1d2473782190146044c3628253052e19ba390c4eb09fe1c6432a870d1d12006c89188dd0642451473780a30226094c96e88d085eb0bd463d832d09d61d8217acc7b0e4213ac27f832d0e1a3a248a28e6f0146044c17a825314551c8600d9123148d1bd60ef872c8dbf00dc48846c1a246006a178c2f10fb519be2f388ce8c8713ac40042f19ffa487c1788a132192285a2fbc11d0ea908463db870e82df098c88180af01dd037e275872a815f060c10840378bee0d7400d8037048e0cf40ca84f90c9a35ec8a984f9091900de1ae801b0c86098c0948baf05be440c7d581e722a63a7c8ac84af015e03bc0b780df085600dc7f4828e8c8717dc1ae801b22a6163421145f786ba3b7400d458d8c26000430387dd11a514fe4818751125914161a78878898713a4482418b919a062c4b7449b8a0a170216dcf7724fd006e00d82da88531b0438743999e6a408a1c0c3ad1c450c666308bff08a6311216dc4f9082617146b741cb8396476214ecd091bce052c671418b865a13240c5425385ba494a0c7cf1f031e090a00dc4f90c9e09b48ee801a849f1b7c2e28380842f0e6423d418f847e3bc4777858d063104f620888fb134e453c534401b80361ff40c7810510a604f4744870d156e224456f8f43109901ae868811d1d121c3494b849b0f41006e3fe801b031e041419984f9042e1de4127835305b601ac87c82530bee19245844253898a1324261904d11dd093e10b824f1e861de426487a511a5093e3bc84c50f4a288210bc3c108a213e40a086131296085c32489290232181c68c4217842e2ea4127421789f2085c3199124842f085c37a9297115a2534387868d0de224fc5d0853f07ea244210bce7b0e8102ce27c91fe80371ff40c78105042e0a7400d82511102213c44180b310f5006e2148e7b00361de43ac84c70f95006e1a587a3252e094c454801b129110a673d866f0ef24a5c49888a50e1e0cc43468e8f0851085e3fe818f020a0a743908643042e1dc626387710cdd085e3bc82168c871c8410b8f4306a22b54744870d0ef22adc26387f114710a763fe845109f2193c14e406b81c20d4427384510ef2045c24d89b30c860b14302908b00d63d223fec18f020a1ff44a28a7b080a298a14ec709053920064d488b3064a265a3fec7fd031e041427c80b90b8a104c0528c9a849f093c48847ff927a16ec4a547fd831e041403287419222120e127894a864b0cc40bc401b86760c9438787190036120a095c741058a04aa2a2c40d0a891fc612589948fdb02b44c847eba2f602b451a47db946628bc2a589788f47131c26488aa8ec313fc387868d1d1e2dcc31b4751865e38640bc46f58992131445346c38822151231ad0fb038a08240e88fee880b3d442029148842f085c129824b1219085e497824f1205063e05f89ae82570cec3618760817f063c3fe8105025602fc0c7891d05d20ccc37a8f010f4622bc198810109d6131c27f870d0e1e3a247478b7d0c6a098c2f282170ea11e8e48e86f50f461eae27591508f47247427584c709fe3c0419984c70e1a1c3c7448e8f256a179486f88b5243e22e237ac4eb0dea25540bc82f11ffa254a37ac4eb065e05e483487ed1175063e082812b017e24740c786f5137a033445f46f589d6131c27f870d1d121c3c1b2833b07421bd43d182df21be434c2f287db116d1e8e1d090d1116a03344d846f589d6131c27f870d1d120d941d090d100ca1c3c37a82df21a6097445b46f58dea26c20c7c18f123919761d08364831f03e427584c709fe1c3c747818f137a1e8c3d583650b4e1794567418f8c6639ec275825d0cb902fe0958105017e24744f2818f06661e6683387ce8ea313ac8a8895721a2253a0c7c247031d1bd64018422831f13ac03287ea817f041409588010dea02fc4df834d0ffd02fe4f1812b138202fc27c91f8817f091c4038799048e201c27c82df0e7a) (ReplayFast.packedGroup 6 0x39c46b428b867243fa140c4e70aee13142f5902924d5004e4478013111103be266889c802f005c07742538b8e0e5a077c2eb01de1d5a078c2df051501f603e80f082df0b7c0b7424f89d21c7a106c4cb084d003619b800c83b706040ed4203828e006a0dbc0970419062e1e984b882f70cec2b7411d918216ec47440b3a572009e01380b3134d009e0598987023a05ec27582530992102c280870f1d1e06dc31986d3004e136412980b30006062c2438966836f02cc4d482030672080c0bd8253099202cc4c881b72252257a08ec0030166047412784cd12c1093e129811d066205ec27584c9004e02cc001840b15be11d4961824f0e1e1c4c2d385e501c21a343748ac5011a48141c18b6912c60e4c30b411d82f602cc08e898500d60a0208ec00302f6094c26480b308162b7c3868e8921a20a0408e896a8503080c19c817b040602cc4bb82e31f16257c202899082f702cc0bd42538166080c0138f0111650356165826124ca487a059c0d501660a342758777229e292206ac28d09d61f44059c203004e3c0414040518c924302013c051132e02cc101833704a6014426282032252009a059c05101aa02cc02888b2804f009c4af425382f60146101825300a2093419b912913ad01460288253057213ac14b42b9914e453c49b429791de1ddc539425380a20a5c1018253098a24d494383372252271214bc20304a60a342628545066e44a43f9428d80a2096c4a542898ffe2472129c2890006014412980b311c50a2620684c506fe0a0612d88fa84a723144f9892109d61dda127c4eb085213fa125c5e90bd629d2123c5eb0596188a118c0a7146508460988ea2829b28340a68a2a8407080c4c0820304b62912102c2e50409080e12b820315a6261a101c25700a21c3438c865512223a241a691c904ae000c95d8962834b252c391894c833f237c51a914f130101f60c1807c83171324001896b12c6259c73c8417042105ee0288910829b0b1c2fb4127821e06047d94121a38e3c9203ec4d909820f14078405180fa0bcc780805105e62e7c248411d89ce2da44d440d5800625b2028c07d00a23c04027836480a30bcc1ab84f900a2047427380d4806f00dc47e411d88a20a542c64095843e378a048c29508a216da03ec09100fa275c126899680fb01f4027c193009e048429c8126809f0d7421581a901da013c25787c48123131403e800309c205340488451173e454c8af811d0ee6260451a8301143217ac19384071ce6098416584fb01c21d72048c14d00fa138426280030a860ddc20a8095020a05ec048904d01c20abc5358b3f080e4b220bdc003012a0414262913301c23da43788b3e829b4aac03e835f000613e40d285fd0c9a05340bd85ed1b21025604a81a513de02465238091146905ee12b89a8829b000c05fc25712d902ce922868d0e1e1a742eb407d816601f44cb914f14b902ce477807d80fa02fc00180b30d1a1c3c55b811d1dd613140bd842314fa022c0a68339043505ee5cf85bc829b000c059868d0e1e2adc0c88a24823b27bc5cf8a04817f01f4262800301661a343878bd504ae2642059d24515de25b203ec07d00061f2446f8b9f0166163447a407d80fa02fc1a588c081f30b9489e407d800603ac46f8aad06ee167403e40eb84ae22ca05fc105063e1f24262877c8167148403e40ad8c0e234a055c41110290246203814c80fb232c47e87c70299014617185ca806f0b2c39b40278d86269a001c0b3006e01f41368027020a014400187a30ffa02fc94b870f1d1e092c04889310e4624ba048c26d004e041400188ad04da006c1748333004e1ff4082805100061e8c94b870f1dba1dec4a6407d800603aa028c26d004e0414001801b01661cf43fe84510f1100de56c801a8007006c0598ad901f200dc001826d004e1dc405f403784da006c0598f010006009c3fe845101f2131c264909f00a1000e001826d003602cc56c817b0e7a009c05f87fd08a2132401b824b00f9000e136801b01662b640bd873d004e02fc1a8841f0ffa139c228814722f613fc8a180ab0e1a1c3c08e8e890d1a02b412588cd03164acc0488002815b006c0598ad90e7a02b4458417b803602cc27c82e916ae0c2c2e540d582f625da059c26d004e041400d87fd09ce02cc0cf80d520d2229c44f854b1155035606a819f04da009c05f80f904a228e207cc26d004e4a1c05f40d584da006c0cf8203004e02fc1a880b30ffa139c22884f909fe450c3878113023a1bc406a80e101f2427c4688427119d080e1188c7a833f009c059801b048e1b8413687fd017e139c08284ff0e1a3a243b340b384da009c08280b301d6120c05f40eb84da009c0828910816709b400d80b30992009c3fe8adf0e1e1a3495880e109f2114405f83512286044c06a824b0fd5035617487bc816709b401380bf06a213243f6917a815b09b401387fd017e0d442649143023a45ec0568970804f009c12b80b2804f009c14040b3804e1b7a028c8d100d623ca01bc8cd00d62362001c1a1033e014406a80eb0cf2000c3f4811d0ff1009e01384f9049d009e013803700363c04059403782f200dc013801b09b61c24045873d09d61c3474490d102f728a43bb88d2806f009c00d84db0e12022c01b870d02f3171428140378036009c39e8e8921a225da013c03702f205ec00d802701f2))) (q (q (ReplayFast.packedGroup 6 0x33402880270006006c00980af098e082c032803706ba01ac0d884e7067602cc51440cd869204aa057c19701550146055805106461324013801b0362000c009820b252e1c3c3468a9d031902ae01380030036004c891820b00ca00dc1ae806b0f0e06c2028c0270006006c009912300a213e48fc88fc80d70cec871812905be2ebc1b491f0806f009c00d81b10026000c19d803701ea00dc26380270036004c8918051115a1acc46f4037804e000c00d8013224613e48fc8037004e006c0099123129a03345234037804e006c0d8800300a2004c47e88ad006e01ac46940378c5a076c05740278156009c01b80511196282c862812312d902ce7748411217d02ae01b8a0b04ba27ba013c027016602ac26480371416283443984110a060dfc388896d0cbe0a2c0d289e8804f00dc05981b1004e019419a90670fc902ce05580370992282c506841106fe4ae44b640ab80a2232c01bc0b3015603ac01b84c903622b7c387868d0aea0234013801309f203bc7838f9d21cd03be01b81b115be1c6432a84cd148e0b0c51540378362014401b88d2815702cc05580eb81de03aa091c01307420cd407ac3b915bd03be07a80ef074239fc91f885c81eb078c44e40eb8166014447e80510f920be2055c0ab016603ac09180ef074201fc07a915f019a0cfa077c6ed01dd048e059802700ca004c27c864d0362133452382d514ae1e9c53582e507263782075c05111fa237c19380ea8167014409180b3033e04f41d086ed15be3e7c43c87111d960b2c3cb419f8992004c01381b115be1c3c3468575011a4ae42da8f068167048c059828b033d04f60e4813d15e50726264885d06fe104444d419fa57203d40cf842322be03340f0419f89ce1bb48a8885c8167004c0138b870165048e0288123109a067c14588fb0f8e234c28187110cbe037c0d2c3a105a23b2a0cfc05102ca237a091c051004e06c40cf870d0e32048c744865511a60b0c86888df170a22b20cfc0510f8e140a091c123032f01440b2c25d11f5048e009802700a22e1c46f40f580a2067a06fc25b116502ae0098b87004d014602881230406282c73d825b12d90146028835f05e5021e355838a80a3014409184c70c66051c0cb80ab099a021c1d0800d0b8a037c280870d0e1e3a2474780f502ca0694514921f14d103d64bb92c7122102ae0cb80510246131c0a380ab010e00342e280df16d102ae09183ff098e18cc00984e7252e39ec3878e8f015603d40e48165034a1fec53441c992221fec4c840ab898e29cc0558996832f01445228197074226043b98164832f291426384e7015639ec4c04051839217140cb81cf066e004c27c8050839f004c01581cf0a8600340f68263129507b609181ed0e5228a20f6c5030026048c015870d1d121ec412d8976839f114430981cf03da28a20e7c0130056114412d86130f9a00020cbc1971506048c16b81cf0742096c4d441cf8246140c388865f0d0e1c4c37482f514ad065e0e78543001a048c1018013005600f4116894b09d6065a116c1cf0a860034009802b045a098e12d8910845b13ac0918203002600ac01e8196839f048c28187110d0e004c0e782d7050229cc07a894b022e47bc52a41cf8246140c388865f0d0e1c4c3748013039e08b407a82d705ea24d2116c013005608b4127c25b132d08b61408122839f048c28187110d0e1c347448fe105ae030c3c941c9948e291420881ce832f140c3868e89032d03d619b80f48247048c116801b113a0cbc3a686c90392223a116c123002600ac107c85d04b6226a0cbc35505c2077c10082b107ee3bd2082c2e124a5004e08280130fed04160cb80130dfe0414460827f13a1065e0cb81b10026219a0d8c3a1004d065e0098451032e219c0098027066a1e620cbc01302f3278c12e89c080271bfc0828013036205e426683a1032e459c346870f15a6072452541798dfe04140d88179001a13342a141b18dfe004c3ec8105036223f40f1ca8308222bca0d8c6ff002606c43ec81050c5a17140f185030b8a05fc386870f1e3a1a348b388fb0f9223a447a80a909ee0c847a241e38dda1f4a0d8c6ff020a004c0bc826d028e078c10783a1027a140c386870f1e3a1a340d89167094223ec47485bb049d06c60d886e30d1a1bc48b38aa511dd083e376828111dd078e1ab84e1066e3c3482687070fc505e632e817900261bfc08286ed04a2237a0bcc0130dfe04140f182d30d9e1b240bc41e38dfe041451a840705ae140c388868706ca46fc07087748363039c07188ee8027078c0d886ff002604120f1c6ff020a06c4193802683631f640d88255113506c612880270dfe0ba45c280270742139c37f810511be291c26483430b6a3b2c131870d0e1e28d43008f1d0df21a342ba808d145a0fec1c984770b7212841078455036208b430281e3052d0ba637f810505d21bfc5c2802685d3009c1d08a4707ea0ba219fc853124a459c346870f15a624d2197c89d225621ca131cadf11bd073e27c8372815f0cec16f80af02de098c8309103039d078612b825d1219048e73d802681270b940918093025a0782193c4cd07410c9610583351e0e4adc23243218b760efa17ac07323de166c1de842c85e3162415f42e991be183c51d42cf815a23d2166c00f23c90b1e02f813e85731ea4146871c852f181c50c428d81c6) (ReplayFast.packedGroup 6 0x8b473f818d015e13dc8ea82cb01c60ca40aa86850d1a1ae40c3848f011e179476580cc815f0b2c13080af02320a9a013cb9f055d006e076817901ea009c1318065025204ac194828116b6068434b8e890d723a3c3658ec7177207240c6801b0672096c066820b1d9616d42f282290376445a131c2550391009e0538026847f044c59441ab89ae39b473991e500ba06aa0e6c23f141505c62448170815307d412140a5814a098c05481cc86e704a409542038406000c4594369811210ea0c7c399031d0c9e3bf8f9e8157184c055432197c60c841938c4486bf08247f781fe86a31e0c4a2434f821610ec85c42b98a5e3cfa11fc5e90bd629c2109c23f0426090a11dc57b04750a3615c828d11850b5650580e305a90d2e12a825d13750d062868466867f40bc28c433b8b621132197c389233105266898c67029233b2193c3ab18b50c861db838085fb0bf4522431f894e41ba18bcfc3071d0c1e18385db0eca2e42183c5db060e0ecc1d28c46860f30ec1d68df885fb1f5c4e042f9a1ee3a6c26f42f58952413a179c5b3225d0ba616b928285ab282c07388ea854f199c24c82a685a7105c20d810c853313cc244858e84830a5c52042198c0e286a0fcc5131ac107961918a8e83030b7410c4137899e18e2033c52b0a69011e6768d13029637ba022cf31093500860c1818123660074033805d00420d5418b824123ba4adc02385a7097e12b41f4917d0089041e08b8119124d008609b91b3030205f40c1801d001e011c2d38317060e08a40e2810700ce017403480470b4e0c5c18382291dc207e401083d7150e033c595402195ce2a1c58a8b1f164a462c5bb8b37004216047bc413785da0d541838366816f060425a84bb0306007404c806908f5003612a824d03c9000e00682d30532150c009813720960d5c0d482d5000608b42528f0b010202dc0338af50b8e04ac16b82e11a750b5619b9262826f04cc09b852285a70a6415742d18606479a161c5e9048d000e001925a8563000c34142af8006137212fc00304bd0a9600184b08503000c933427f80062142134c00312b1098e001891684c3000c53c424f800625a2123c00310e108c60018876845b000c44c42178006225a106c00312e5081600189a08407000c48541ed800625f20f2c003133d078e0018992839f000c44641cd800624e20e4c00314fd06c63808ef4834b4a3c74e41a3829233520cfccd519fe052460c41979d8e295a0caccf905b632720b3c4d71d5200f20aece17053e34120a6c4f51d4e41041bd413d8c5e18c4084412386021a9207bcbc1000103b600188f6815729ec52a8a2914d2181c56e403d8026150c0558489007a13cc26b864b0a3102fe05f8550807b02ac899803d02ce442c77f84d70026150c8978e7b01da12241ec809b0e721e548e2806122ba1704075c24306c902fe2f287151bd6396a01ec0130a8605f405584f309ae18b48978eff0796130420c910b068a00f41fb85ff07b20f9a01ec0ab068a00f41f38eff09ae004c2a183d9225d00f6055910b22ba004c2a1848909e644cc05f815d1cf600f417283ef042d02fe05580130a86122405f40ab9cf602aa05fc45702e902ae001922e80ab000c529404f9ad6033c60a40138006004c89b90e88027004c055804f017e39ec02a90bd01c23c04506896d13fe04f490840bf809e03ac73d80be81d7013c4f7409389ea0bf2027c04f039a004a02ad0bd01da03dc1aa86470b2e44543978528809f004c02a804f029a024c0918607125228a4075825914423cac4bb414d81260a5c091c451012603ee309800080ab03ec22880930c2602ac00982d50246192c0a68a2b0c0e37cc02a894c829b0c7c277814c8247004c1dd8123032709744a54123854a097451440fb81260a5c22886130156004c0c98123142e03ec4984193877624cc8858a19048e28ea07dc2cb04c208c487a40938156004c07d80930c66192c2fe922481f70d6486c84d7221603ec2458195227e192c1828519095e112c7e085690bf63bc41224093812602ac86c8e7b03262532049c09305aa0c7c0cb91750d963a248e48a68832f0974049c093148e064e77f803d0026114492782e5013601dc88181e504d20812049c0ab00261a44228835924ee3b64049418d80062a020bcc003128d033600189a2806f077c92a40138026033489b89af019a004c0bc8f01053244dc5cc892513fe00dc4f44179819a004c128913713dd04f67b6820c8257000c5044129800643a2066c003019a277a07ac003144d033612880cc8027004c055829902f2094407a80aa8247192c5ca85fd0c1239aa07ac01321b2114430982990f0903be12a8a448167000c56540ab88a2000c12f80b30c9d004e055874b00260b54128928d13ae3cac95540eb89961f7a066c01b00060332052c003014e02944e540cd88a202ce5cc84dc815f000c91a40ab815602cc7808013015e004c73d90bd01c23c04035824e815f29cc05790bc816702ac00983651e5628ec26b83411ce602be070806a8157000c009863307c101ae20a82ae80cb000c4ef401380a239ec00989a9049a2792009c4e1209a03b40c980130c8e165c294872f06dd004e0018f0114de2e6400940519cf60d9201bc0a50345009e0018a648037000c52140138006289c12389468007009c00d81b109ce000c02880ab015e)) (q (ReplayFast.packedGroup 6 0x3401b80010c261c0490c85df201613cc7d784d11f86105c90485850202112c02c8200806f009c176836f0c8e02b40068605020603b40918309066600dc2fe412385da170c279836f0c8e0d9c1888037251e3cb42b585f908323cdc23c410380fe1f3c12a80aa81db0bb41b786470b8606947a08566819b184c85a8fc3082e033425e8564819b184c20b8fc309a213cc26080cd06e20f2409140cd8c26105c27984d109823f0c14c87011dba3ebc1e38448815b0bb400680ad0e6602cc0d8800081673b446bb40ad804e0bb41aa92c11dba00343f3900b1de601b60008d370c3e35c201bc4f300d9009e0598027002f072412d80cc801b005c01b8027025202b424381c9001a096c1aa824f03c60bb485388b3032208340768131200d02b601b8017015a0b8c15740ed83be0032056c037055e005c8338305060602b40ef8b05038e058c2b640ad802e00dc013800c806f005c245848903520dbc2898647015a0ae43098f1b1dea43fc1e0810306064b4c0b18f6b160a00dc29e82a1039902b600b81a906de144c24480130126000405690ff06a61cec0768303057607d40ef8168815b005c0d4836f0c8e122400983f5091602b405582550f9e3b840c691dd0f9e093412a81b6831b0fec0e6818c836f181c4ba40ed8026419c1a98303066a0aec15e8f1f02c64a547058fb101d906a617680168027004c2a1418f9aca01546a24103840e082478f9099020505b6625839318ad05a694a920f1c15005e00b816d05d605a40d4863506c905b600b80b30916059c244842302da063c0d4c2e503be45b42ea85850b0611f20b6c1a904ba05b20d4ca0b06fa1eec32c8a3682db09541a589ab0f76080a0b4c0b30912063a07cc25b04ba07b201bcd4f1aba0e5c6bf4017816600dc00b85130912108c245816d02c6024c4e18d61194e098c07c825d127614ec52c876d24a6287207cc2630cca28bc4959253082a1e6c3ce4017806e1224245816d02c605a40d48365036e0d947ac807900ee007400b80f92132089435d904701dd03e607c83430b6a0be411486bb062503e62fe80f8835312240b6816324a6063a07cc28f032e328c0638d6a806f024c0b184890172063c01b8ed901f103be30987cf0002094412040c9981e032463e4093812606a434580ee8407236c12a88b681df03bc4e041a981262e143af87f4801b0724006825b04d1024e0cd80930392096c0598027173e480c10183f7049e44a4181833915a2081410686070bd20b2c88d409386ba454c0498b8521b2063a0cbc1cd04ba18220c7c4230c260004120825d0157181c5144093812601e41ae915321b20fdc0cb8edd258242dc89483050c26063c00081a90c26000405583fb84b61f320cbc35d22a643640cb41a98916144c2fe804f0c0e06a451541978c26065c00043f788460fd604590b687df13cc7a2412b82562baa1f0cf1f057d0f66003838e87a7141c21c43c59cce39542e78e68877f1a5c74490d30d9615621dec4d7002643842a1421b866a086a1dcc423207e184c07b43b78b6643821dacd711aae0e5c6a343b3a1c20c7e25385b321622baa156c4f3063e0ab417943b1854e35c202ac3b500a90ebe2008054875b103c02a43ab876601521d4c3b100a90e9e1d78054874b0eb402a43a1875601521ccc3a900a90e5e1d3805487270e9402a4325876e0152036c48700d90bce24482f284a70d54192423b84a61ea201ed0930079014e029823a802f004400b43898abe3daa146c28d255d0e1e26b8e6d006a36b21c0c0110f810dfe5e3860280fb022c2118f1700fd01b620b806d1fa6049403e40f781ee33e218ec20b066a0d5418e437d8cf6236a19fc4f3067d01ce039805486f7100c02a43779cf6083a1b9c25b10b90dc61e58f4480df165403787ac827f017c8ef8eb3027d0d1636e8054854f166c02a42a1854e0a82194d15d1e6d0c862878054860f0a2408b8b06854f17642e842a18ba63592146c4d50251016602c909905030f1c7a2427980aa19ac6a9426387260152130c3592499094e0a3828c8433038c07289648353179c33141978482095c3e6418d8f9a181c8db8a2a830f050c7b1417986420152081c65300a903b61838054817730e402a40af88ba127c22d403d9e1600f202ac5c9145a02ec444805501da02ba02ac0550f66040a057c17911c602bc52b8b61149d02be0578ee313ed040e02a864704a502be05786930e9e01540bc88e30206191c0cb410384da061c05d8179021601540818cd4830f42d402a40bb81762bfc0578055053202ec85a85fd13ea364205dc0bb00a905e673d898704b62952076c055015e13cc076414d88c2124a081c0e1217a0e1a057ced50206238c528814d1112015405789f701c60ca416b8179126a045c941876316520bdc3428a570d7209e42cb4179829a222405789f705ae040c47180e300aa2c8496d823f14ad02be1e080ae829b3b5408188e3015e01548938a5714aa431439d8986820702bc08182fb1459040e528817914ae040c0098888820701541be893509ea0d6c21281a923d627dc0998533149e164c04d8e6d020610cc0a6417994a201541a282a1126a061c0bc8888830f004c5284179a4260dc2095c4a7259d03d684c8cbc81db12142c940af81f60864528403786b200da013ce7b0e76006e07a80b300360d5c076802706e6) (ReplayFast.packedGroup 6 0x9406181fd181d0096011908903fa2f9c01780250092008c84481fd0ac2156c6498c9f142a2af400686a70db202742898ca6805f008c844855f07be07f42af8c088047008c2af8049005e13f42ad855d039200ec26f8339068603e201dc649004700bc0fe855f188237f42ad855f005e384c01785610abe36542ad855f009200bc01d80230c321a7c3688fb522f208cc2968e14807707cc6da8db903e636cc28981c90b9a3b946db402f809207cc2ad802f073200ec0b58dbf03523b946e041a98b9a07242898dc282d700ec017839900923b940fc802f007600941cc85610ab607240b586ad22f238c40dc86a70db206a404e416b839200ec0178025073215842ad855d1e2a1a840dc8e331b3202742ab816b19b906e655e85cd1b3500ee017839903e607f42b0855b03da36f46cb8abd0d3e1b448bc8ee51c4d00be0fe803b188a07f42b0803b183a156c6248abd0d4e1b64018802f009205ac04e8513189902762a381b8807700bc0f981fd0ac2156c2a3803b013a30ac60d8c2d02d600c455e86a70db206e40fe81f30092144c61841b9862a125a01dc6d50d3e00bc02481fd0ac2156c2a381b900622a4455e81c120fe0e2c2bc8c5d04da2f9420f816b089e042c7cd803b0796124c24b84d7003a141c32241b983fa308460f81b91dca308a0dcc5cd0392144c613409d8ac207f402d802f0da23ed47eb82330a5a308c018804903fa156c2a3852d18be31a40b58abd0d4e1b641c5841f092e144c638402f83e607f42b0855b0aba06e4017809d049a312c6178c6b0c323e0c34f86d11f6a3f5c119852d18dd06e65f98bf117de2fdc02d80310c321a7c3688fb51fae08cc2968bf8813b027421081fd0ac2156c60e8c4904ea087c0e1409d884200bc0f981fd0ac2151c1c586d50db61b4432d85571836016c7da8fd7046614b4611408580b609ea024c1f303fa04042b0855f0ab6347c0f482bd010e186434f86d1013a157c08081fd03e6158468f81b900920af42ae816d03d2156c04386190d3e1b4404286a70db20e6414d8cd8810b30dc6d88df522f23ed40428e048373158408081fd0abe07a468f81f30ab614bc62781b91b8a38f430c869f0da245e471f90ab1962075c7ee82950afe3b9c72041b99bfe313c1cc8e16810f09847014049857a158408081fd0abe07a468f81f30ab601242a3841f010e09a40dc86ad22f208ec29682331f6a386c6fa8f090c3106e678a86a10716186470140878a8e30dc043809c809307cc15e81fd0ab6157c2b0810103d2347c024807318a606e404e42699b620e646dd423b8476381204ecc37188630a41348fb5010b08cc29640498abe156c1f2816b092e4154042803b0ab60b0404f810b05ce09f4024809c85830ddc05042bd83fa14ac157c2931c150a862898412853311bc86a426984d2310c614906d18a909a61cc823b22f236ea130ce1b0732314a129cc0d073235520f6c1ed18b9093e2f4876a849b36741cc8c24847b30241d28d42820308f41d6837b0ab6157c2b08d4b0202263410f8d1a82030eb42ad855f07fa07241bd83e5011a1aec2b0855d013e3b2c4738a6706622b1416486930d0a1d3c8648ec714b2282c2248b630202074416e807f012e0b1450e8119005508f62ad855f07fa0eb41bd83e50ac21574295854707560e4c063824d047a093c1cf8d5a849f0eac609424d9a3a0e7c1498be8847b0234018821f157a2634353809f1d961b644738a670716470486341db8246144c1da418f83b6063c60483a91821063e192818e84770e641d58e1c831f35241d5818e845b435481e829f1db508ae1158393074a3102115cc4d075637f20b6c16d1c3e315c1cc8e06844b0b041f042199c8a0eac632420f87520154629420d9832354c104c3991ac1081662e82039c1a015472b41ed873238920f4cd1f253e00c461b416d82da37ec1d28c3e82db0eac0b641e78476042c3048cd6815702ac53d41e3874e30320edc18f1819071e47680e3037727f407288c8836f086445941b19cba0c9472141a189a604a20c6c129091204c416f831f02e905a657a83a30ea504de25284a7026d048e09181691a920e4c6ac416987520e846a141379f2e11e2057c6870ec5019613180ae805701cc0ab4017802e00ac03241239aaa35141cb8d64820731641cc8e2081b70d5410583350e2d02c61e38444813b1e7c30e8880812f025c442825d1135025e107809d012e08b42a6889d0b4e226c05885ab111e0ddc42683af054e0cba058c5a70162036c42940b184160cd438580b081b708b42a6889d06ee21348cc87431d12082c1988335111e13c405381a12386067417b8505011a044c276810304a6079c1138873174606ec2c58137058a0afa058c89b06e608b404e835709ea47ac96d817f1dc2036c0d6831c813b226c12a8866812f08b42a6889d06ee213419a8f0715723ba4046809d012e1a5c56286930e9e3a84081812310a605fc2df92db045602c418e80db1dc1048e282908d111d040e116854d113a13b42f4887281db155410585b50686076c11e40cf85c2077c13040cd80e63062056ccbf1922114c65640599a6a033c6034037996232b41d08cb8805b009c056800d006e0bb401680b3000100b60d882ed0c26170c0f487012312476c0168059071e40dc1da4059819a2bec0e94037804e0bb48c4836f0c8e)))) (q (q (ReplayFast.packedGroup 6 0x410c00b41a19f86005a0ccc4f3002d065e2848016831b141c00b4171890a005a0b7c48b002d05b6268801682d713d400b41698c8e005a09bc51d002d04c628d80168253146400b41278a2e005a08dc515002d043628880168213143400b41078a16005a080c4d7002d035626a80168187134c00b4045802e134c2c18044814b14ac1c74069922243144a6404f8b12009200dc3531d06419a004c009000e00cc07f4017802e097c327828b0c91005e12f864f0c92005c00d4027804e004c0274027814a04a40138f01009f01cc04b4027804e0294038804d054a17f43724027814a009c19b8707014a04a482c8003009e3ddc086404fa0b2013c0528071009a08bc220843f00d20404209816c808307fc10380412271013e17d80a50252030c19b870720b23c34052804d0006038402785e500e6085c123827f0462073c19580d4809f0b4c03881010dca3ddc08692cd07ae013a080c0730586085a061c027014b01c426b807306ee0ef4009912f0a2600b400982e31fed013600b825f1dfe005c88683d100060cdc1b6835501720d4c1a3836f2402138c32091330ac60ef41bb804d002e14a2026c5c7058a03840be84410236401492c85e109ca141c27985431c1607f4026830713660a22026c04d078a041c68a404d864e345a00bc04d0c8e005a026c0030172191c02680178466005a026c6470006171c0e482b1014a328201ec027026e06b4061804d026213cc244851102120b9432b91a721ca2bac01a8101096e049c01e83d702860ed209bc137216a009a09bc0c3026205a42098489077a43841db817102ea04dc0c6860d232a3cda0b4c0c30262027c20940c3818643cc01340c38186058e244802682870b940118103815a0bc42cf40c38262030c23f8103015a05e2081c13101fb0ab401340c38262030c1728656818704c479780c3057e0b8c179864e8187183415740ad80463bd2026c027009a449c05680fc809b030c026864a81fb009c24481ad026203f42fe404d804e059c24480c3026218ec31e804d028605a4081816322ba0e7c575416980720be20b1c41b004e122408191c70066043c17291a68287009c084c4890421013601380c3091213cc26a863b0262105c02690e50bde17cc306874721623cbc084817507861cfc15482130b8d040e0138489035a04c407ec7bf01fa472a051c22b0145030e12f90b502060b7c06185fc8207040c2448ff68207122409883b282030684870813109120b7c32b847f0c162014080909f0c95040619d828c81fb04c424484f305be195c23d84bb096e11fc1d980fd100a09941428fed02de0b7c2e38101056a0acc030844306ce0d92080d1f115ea0c3432585a5036503e65a9900e8187135487040ad890a13cc09882e325a242cc7e9409f89120eca018c05f0061025667a8cfb072e33ca043d1e5033100ee707803b18c5014e78f816880931afc056403189a201ec0a184850ddd00962cf8023804604042b0855f0ab615740128d1f009200c40fa8f2f02da021c04f82711dca014c2e68a0b051a4a9c740864a80b7094c6a2405384763152018c5610202009468f80230abe156c2ae852b012a378c7018e4b1b8e00c4848869f0da2016c1cf829319663bbc029405b80460404012855b012a378c2ae8e4b0ac2347c2af8e030062424434f86d11b8e386c02d8fb51fae030a029c05318aa37947fa8e4f0cda38fa04ac5610202009468f80230abe156c2ae852b0a8e07fc1cf8eef012a08cc11b80b901261f8204ac21f012a1a7c36880f91b563ed46ee40f9843e025435187250d3e1c9c36880f91f6a38742e6900281f3372c6dd8dc904e20fcc2e68dc51952282c00681cb25ad025604a81bd25aa376a061c2330a5a3922024c101004a157c02481f51e5e028e0818e08809300940118101009102560188a91012a424410f8e4a813f376c6ee8399186501262b08d1f0abe15742a38e091b9a4b2c01881c10d3e1b442ae8e530ab639342b08d1f035e14ac2a38ee51ca215ec2d0805306f232dc2ee82931caa388496c8700804b157c012809f0146104c6988f2f0091028e04f802503ea34c204fc0250826157c289809f03ea34b204fc5131a5a144c7978c0f0a4e0e646ab4081811202041f4409d82c62f1c842404998320824293403b873238aa012c1d5004615842af855b0aba009401d81d503fe0dbc65384130c7e134c02e809d09ea024c28c92d723ca40340e592050926065c8af83f11be100ee2098513193a008c2b081ff0826134c2af855b00ba027404987e10046156c209855d0076012204ecf951e1e0fa2024cee50c960f9c1808ecc80770d541b38ee51d9900960ea8025007614ac011856103fe0e7c209855b0aba012431f8eef046a028c0ea85610abe156c121809d12b614ec4f0870303a2147c04f809314160df473f8096813b173471a8e151576369a024c0250146008c2b084130abe157428980b300021c0415c8ee5052a1dbc90581d70a761ab42e686a11a9a2af4691403b814600ec2094025814614ac0ea80230ac207fc1cf84130abe156c012803b805e3bbc121402f84b60854051853b0b7e0d92012cd4b1ab64ba469040238ab607f401280230186304a011c025005e008c0f981fd0ac200ec04e8c03180a2af438d8048813b030c01240498a5614bc7ee81d70afe0a5435480008077) (q (ReplayFast.packedGroup 6 0xe8c78f801a803b013c171817717320f04021817501ae043c21b812d003a419c1848182809f020402080bb1e3e04d2020c041005a0b8c027801a8083020430982e320ce05dc0ba8335056e0f040204091817e35c2035c06b14ba02440b48a6b01c623a4780800306ee41647a1893d01c227e408b82d70bd20cac174815505ee1a22071c0910436038c447816914d629a4862873b1321038e048821b02d229ac73f878a81230244474821b1612079c4fc809701c60b5c0a8893d045e073c11f8a6a843711443c741e794d2086c2908991218a29aa0a8c09111d2045c534807304aa27441aa854903920dbc4fc8a6b058a0542048c06b14ba3c04001837720b20cdc7a1893d01c227e4174834706d901ae0488a1f06a60f040e489f914d601ac07080e920b223a20f1c0c3045506ae71583a11cb906a60da80ad18e903361508253019a025a09fc1ab006a293496b81a8802305ac96b807b034e004409f409982e2026209ec41704e204f20e0c3f103cd03165ff80c5192104960928234829f07040f1405b829e016a13ac42303df07bc00042459c7239541d28c74847b02ac00041c183820e941928d5883c735540f18d64844f31041928e10844335bc6c183a11ac100a67ef8028843307d43da8242841f05ac5c741ef8dd633fa0e3c42315f21254592410180c63d2c78f86d6810f040404341bb85aa06ec2d481b6810f416419b844f010d06ee0dd826d01ce071a09ec1710469047608e88fa804302e4010835503de082c1228583004604f418e8f771dc23bc494041ef866a02e4783820b044e07bc73a8ba281b3036460642058a8623d2101c2a11831070660883a1181506f65a3878c82c706f413e8163074a319a0dece471c420e9c62c4163874209f20a7c23d07260eac605411f8bfa07345fd40d99996053c69a401f803e012c60983a51acd007e00f8d5a81a7012c00f80d31892314c1d08c6481a7034c19283a51c59034e72283a71c3500a60d68109031a010c21f83d7078e1e44357852f005203640b1841c809735cc1508d888053010c06c8dad2549007e00f8383040e081401482a118da01541508e628053081c00f820f0431007e01480d30096352c08f8f2f1bae2cec72b81bd073a19b46888d870546015c35686b10d4219fc10184510332117c0b8900107ba42646748c8b1b463f9c00f85470a56070479b826d089d080e72b8b3b04ea39142be80c51985047e6a5802901a62cec95e8f41000e3f8c12383c70341034e5e48b890abe0882060c71b0aad012e0148c3d18ca161c2af8aa116764af47a08293000e2fac1c78247078e0f3c62980c117c900a60258c3d00523172052c0c3078e0a62014c0a502e24264610854f08d630042348d8708be06645508b3b07ba2f947978029185a015c35686a1038209b430d8c6b002a0ca2052c285087a0a2c635404b840601cc192804b1c7a02942be83d7197602f464340a5864a012c71e8bbd167606641408f2f1b9e0f5c643819908a22ef459d80c3078e130423784711b0e342c15180570d6219fc80080bd19ca32ec02180a50525012e1928b3b04ea06f4146845102e211a423590991b0e341c68f929f1e5e012c2a78dc70546015c35686b10d4219fc0e09001023e09b467080d306350a3659d8275050a10f4725828b8cda2daa142cf39050a0e6a0dec16302de06f479c82858a560f6213ac109031a0f1c13a86af08be3ce41cd80112525080e19285990406380c1508e1284ff05f41ee900884fb38bc1928c4c84f7390c63183a51c5509d60b6818d085e1aba137c2a104f108d66078d7100aa351a103c587004907666318e5d00aa383a0dacd61036a0e5c1d38c40836b319c1cc8e10829301c42b88325029103fe822836901fd04be5e38f6281d70a840754125873e0ed2075cc0f1ae2015410340bf981e0e9c6ab4099833205b4377407980ee0e440b180c300f2105c379824d03ae06b40da407980f2020601e802c80f302fc03b839102c604bc0fe81f5013e02b4138802500be049411a84a70b0601e404c800101d60204325863b016504be0b180bf00ee0e441da40eb825e03aa0dac199013211cc0c140bf82c600e41c78e9b071200f403b83910e0214c405f407782c601e403b81d9036a08441c7852b073e355a108c1a1035e105c1e3821083b3076413790b102c609d41cf806d0f5e0bac8ae427582c6066420b8f2502b6168a137c1d902c60ed20ecc02302c6167c2c38df70046167c2c380ad0b06058c04f815b03ea07f40fd8dbd1bbe365c66d8e271c5209bc38d81d8843f157c10f41838186060c76742718332009405686c684d30d242d6409f804a02b434a4017813e005a132cf19002d00be0178016806300c400b41db83b6005a130c3d3002d097e4e1801684a70ef400b424da5a2005a095c12b002d091e1f780168477153400b406f80de005a11bc387002d04fe09f8016846b0cfc00b42338682005a118c34f002d06ae0d58016845f2c8400b422ba20e005a10fc317002d085e17a801682cf059c00b42158f72005a109c3bb002d08462b280168413149c00b420789fa005a0fcc573002d07b62c7801683d31d6c00b41d78ace005a0eac361002d074655f8016839f4b6c00b41cb8b2e005a0e4d2c1002d070e2df8016837b467c00b41b99bd2005a0d9cea7002d06be85a80168353) (ReplayFast.packedGroup 6 0x1a02ac04b00aa041c003405580ae0154025817900de0664211816b0afa000464e86bf045a0c9c0628d0480af01540cc805721aa05e202bc19921aa0664083809500ab066402a82b91de9015604b81990846012c10380730631012e0258199031a065c0b582db03d5012e025816b0332050415582db02d63b94121865080970664025829f007605e2025c197031a0e740b14047801a124a021c00d0282005201dc107012900de0b580b0806b105c0b8814700e60a9c04c827118b500a63088084802f184c11e4015802a00da003c007017e025c00ac029002a001c67f801703ee07c40a38279206a018c8f28d831a6234a46c683631909005e0a38029002a001c00b80350c4209e200bc01719fd00a60038cff005200dc0fe8016806f001c02280968053001c05d8097000e02ec0fe802303f600d431092d703ea00541b78d411aa635846988ca71a524ba4081825b0e89005e6a0814b19a900560038017006e001c01480390c5601ec96b8061008e07f400a804b0076078c813403b8052001c01b862b00724b5c03d8061008e07f400a804b025600ea00ac007008e07f401c807b0c5600a400a80428097012c6cf8cdf1b8632bc71b80551c5d012e02583a1196e338c6e68e531a3e01560608f7a809739946628dd91b4a33b42ab85812101011e003803900f6018401b8029008e07a41c48200808f011c003803900f6018496b862b006e00a467f901100963f4407a8097053a046402a80c7191d01560a58de11be2039c6d7404b805204da023c029018608ac01dc03b000e18ac0148385008706ac721403b800e00e496b8029202e390c0638cc0806f00a40038039213207dc01d80430c5610fc0fd8036808700ec00381fb0c5600a401c80371fa2010c9398de6808733fc04b80470742337c0a58de0806f001c96b8037018e390a01dc017000d00a66bd8007001a18ac7e881ad00522dec5a383c702120634006878d029a1aba014c18d015a0e240fe81710f1a46240e34007800e00ec00680290086360c103820c8087001c60c8055041100a6014819f012d001e01d80070b32058c02180a318b20ea4620859902c6003402b849308d231d479b80150095028e02a83251c1219b472a861b1016394a02bc1e90735010e003859902c600ec0d6859100ae01541928e09176e3954021826a80af16640b18591035a31645558c7507523104021804b8c3631ca021c52b0a6e003421e915d0bf2124c06a8265079a425a003ccff000e319c0218007004a319a021cc590b12160c2c38585186231c4626824505460fb422980e8800f00ec67f80431c8e015c80b8ce3000e38840568e551f7a16247e28dcc8087010c0258057840e028a025c03b001a025c67f803b202e068a021c3ab044e00ec0068cff00860e140a4809680872f440b181ad033207a4234845f07ba426473383db191a3694797804301a500ee01d827b009606c4631404ba57a0664061811a807706b467f803b03b22f146318e5d074e38ac0528e61078e0f541eb8f2f009632246ea80570d5a1a840df80bd1b42330484c82470af9029663183a71c562f140d680a4808737642a9822303b900ee0878391007604d43c0844700863f8c126810d01e904d6087809f025a043608680ad1cc104b621181238036025a087c2071c55001e7a092bd000e07a47f1410d88a6343a005c00b006608da07ec00d1dca08641b240cd801a0334001800d027e05c4150864b01e60102066c13f019a07e2054c9a704ae2912024c0a900fa3b9409787b50432012403f823b0439012603e80ad009102a603e812f0152108a058c17d07ae2b04822833d0162062a002c5e10ad2130421a8004812b35ec04a810d0442065c07e410d964a2cdc1d08b2a81fb0034249809500fa06b40a7803925ae10fc21e842f0d6e3d6204ac00d092606b403e818d054206f203ec12304de0ed203ac3b502460a841b782e100fa073c03a81b480fb0ed409182a106de0b8430983b502460a841b782e1001a050403e8001064e025203ec123076a04240068493084601fc07a807d039210c4187802c81ef003404b40f58846072c03f40e99fca3f6c04240e781823f92071c0e701d2211206bcb53201902fe0b080448177056c0224081815a000203bcc191b060e9c6b04045808a0e4403b903e808b005c0d6800d00360114083810d00f2108c05d80f703b62cc4040817305ca184a05dc0790036108c00680a9815a03da040c3c7098202c488f4045801a03f402280ad0039011600d800d01fa03dc21140178102005c0b58ab0802f01140d68081002e02a46bd816f031a02fc7b580bb0c2902fe00b80ad207e09e205dc481249e178c0c140a9802e40fc05d4045826e05bc00d80170846020481f80451ed60ae40f74045818640fc10b83e3244e048c02280a88103005c05f82e5044a02fc0a1808105ca05cc1da84470e6502fe040801b0771020612f808102de02ec15c8f6b04f102ee00d82748103006c0a180ee80b70ccc07a404180b6081c0c7402d831a0f24357401b801a006a00ed03f0689006e020802d03be020400e82ed00820d54049802d00363b64746404f804a3b942c4912c80830104040801d207e0bb41b7808b012600be2e380b91aea355c64e8263047200bc4a94041866a419c016401d805a010404082e302ea0dbc00e810702f2))) (q (q (ReplayFast.packedGroup 6 0x1c144c4402f94ce096c4c74029801e006c0b48015022600a43478687012e043452e4029800a29745778990801f00140c2819b005200f400783d7005e479405e82a1002a0e74106402f87ae003c7ca800d017a01e4019903f08460284017821b01060e5201ec03d001a31f4002808f132100f60148005030a066c01e8c7d021e0974048403d8542022c15083c7007a00545a3803f001604ba01fc015073a01da01ec3c70542030c0128537002a2d1c06e8106805300a400281850336011400680410186031c01e81a1012201b410f803f071202d4065404180820b341f2404581860172014c02901860174002802907aa01140338025024901160cd8029022e0f5405e863b008a025481f8048812b0254014809f0762024204ac19b0052045c1ea80bd0c7601140978a4d012a16bc52e4045808a02fc05980a3000100a6002819b0052030c06383d50117022c15380151b060e7407e820c80530a8401e845101220eb403682071dca00946aa85891a561da40144091800a022e4c68257146101b615383ad1ac900f6150800d007a108a034c0a904ba096c4c040658d1603c451440058232046c0c28005001a0a84032808b02e203dc0398069146228bc1d680e5181a03e46654069869a1cd412e8a5880cb046400282a1001a046c01ec03d064646b404b403d88a200340cd8a3110f60eb40398b71013a3032002c11902362b8c061805d025235c459882a714620d34191803d0116128c8d68251000a287404b89cd00fa0b940348ec100da1ccc0768fac800b2b8c59880c300ba435481f80eb0f5e0f1c002403d946202ec52c8735012e01e401e80bd0122049c032834305f102ee061805d01fe091c10883c9024202f405d809482533b9410380250b12046c6ab8d2d146a04a410d825124ee2742094c2510051049e5338a31143a09a452c411b94d2046411d812302360a840938a6b1cfe47744fc4127833602e435f83ad1935046e0cd82a71ae23b9401080251e4e162465589d08233046c08c8a34823709745344119822229ac534819b00361fbc04b8a1f2202045452e8cff006a050208bc0c30189043e46a808f12f1043603980e502a5033606681d0800f07f41b74005800e0012084c007030500660038018820f001c3574031800e00c207fc00706e103d6003823081d3001c3c640e7800e085206ac00703d9034e003916e818f001c09840c5800e04a202ec007024d015e003805d00be069a004c05700123d8a057c007015d024600380c3024e06b4048823508e24252060c203008102f61908207046902de08980148163192c0e840af8afa0a7c0d340a5819a011a051c0ad074601f204dc46d0029025604c813c810b0bbc0e0407f80360bfa037c1ad04c1002e0d6823280130024005406b801a02da034c00d1d310196006862680c7006c1bb40578036059a025c06323c9005e003817d06b647ac10781b30266005a00ec007085e10fc13f4017813603fa009c1b704b60b52003c199000e048c0b5801314d200740cb804b1296005c08b926916121a64505868705ae02140ab802711f5012e0cc8a7a803b004c0cc8a7b0026001c091816b1296045c53480a7000e006c0cc816b0329004e0cc8007002601ac5314013803a004c0cc80070246012c19c807f24d2045c34c86fd00c9012e00381990026015c07d401d8026066407d8069000e00741aa804a803b05ac05c85c705121afc6504013800e048c0378013012a49a434d8677000e048c039801c812b001c0cc80a2803b0254009806f014e1024003819904aa0344046801d014708ec03f401d800e0cd4053812324d21a5c34680a504761f548fa837501c2028c00e86f706aa26ba051c0070146048a052c00702460d4c00e80a3858a47b204ac00700260cd403780a708120664091820524d21a6c33b80951e1a009c54f4095800e066402b82ce8027004c12d8007033222cc17d87cc802701bc0cc80070246096c4ce87cd010a004c4b64085a4d2045c057869880df01bc034c00702d60cd419b833900d222b2037c16b0332001c4a286071252015e1a9804b85c200761b3800680270f04003c013000e05ac4a5401382d6001c025893c800f001c0098681000e0974009c16b0d7e171c05c8056800f06640038013003a29a452288fb2392095c74489a70d96082c0378a83068616d41148625038a282a037ce890d961a5c13983bf1415007600e834d146a012e2048007001a012c0038055801a35ea00ec199000e108c259801d04ba096c4c0805501e21e1a02ac199000e28d412d8981211a1a5c7478409001a108c4f78ec7148e04441318055020e044c0ae4055800e00341bd80150097041c6b1401d8332001c009825d11bd001e02580970332108c08b800702d6007402a81410c2601bc16c8cf080df286414b8540803b025c003816b0172171c35f801d00af0bf4650401d85b2007202ac055012e0b6402a804b012e06642118117146a0b5c93489ef0d320a4437e860500c9015602580970332108c02a8ed924ee015c51a80a700e647b202bc25704ba269a02ac359000e06640b581df227a0a4481d82bb178e0b6c12482670aaa3bbc16381d303fd012e0b5803b832624ca00ec16b01721afc64b4007809606640fe903f0076012c003819903fa0072003c04b033205ac0cb809d000d012e0258055032e) (ReplayFast.packedGroup 6 0x1cc1ab822f02fe002482c8003018604240698011054200b45fe90e7003e002c0dd4011800e00041ab800300e6073c0078463035a042406982a7075a05c4004905917ea03646288ee503e6002c77b8012800f000c0088073000e3032008c3fd000601cc014400f80060042006c00107820034007401180e6303a007c009000600040a2836f054203641d68a0b05ae0162006c2e10001002603980090006001c014400b86ae477406940098002002400181d501910026000800903aa000c1509294801300040a380090016042c1c0816d001a05fc0e181cf06ae06b407a80c5035e02240af80d30d7a3b64067400d8012051c005800d06fe0052006c009028e002c0d7810a8017000c00580008013000c00080090017009c60c4009801600041998d7b008e10fc173836b001a02b403f8008801b000419982e706d601f402980428017002c1418447050e35ec0b88003001a17d41af400d80064a3c01281b5073a0052005cd7b02e20004199814700160dac00680ad004a16243a986b50029003604d8b7e80170b9c0004007800a0eb41bd893a8007051c0018007013200240a38003000e0264097800105c204048038147000201840fa807b007201d2004c0fb000a0d42003c1470002001c0268f0d010e0024740804b05ce0054185805b03b607ec0d292a6800f00140018001001605a44a58001000e0072005c005000624fc006800b028e035c00782c5003a00940fd928f051e248c88088a2801f0014001893f001a002c0a380d70002003c45588a30bce0b9c00e81a51a79003e0028003127e01c400080e50cd200fc198832d0d0a2834487868d05ce062404686f6801b001400188a922022522005c005028e035c001893f000209b416b80e30bd617f466b81fd05c233ac15388a90322249a001c001000608bc0e7800f04da2934006800b0bfa0b540e68cd0801b0a9c0a380010386003c136822f001617f43f0800d049635fa007c0010386051c3f091dd14160074006c357009e07f4742400b8002073c0e1814700624b5c04c838d015e1f8403e80ad0d790006006800b028e01cc0d6801b0002003c09f80cd03f207440578037002e09040d4400f80220006039800d0002051c0078164803701cc00681470036003e09f800e803700ac325800d0002008c46f400d800a00ea005c005001a006c005893f0042001412e89490a66282a010c005001a006c005893f1262247c49784cb05ae0a9c127400b800a006c000800b114a0974454400b80160034019400b801a192c19e802102fa0a84023801515820f2c005401b805e006c00088b3006a096400840358002095c46d401b803600040178164803700bc000800d11b6051c00d40338c9635ea017c00d014a02c2006c001001a237c015c00102c90036006802b000a39ec0f0402b842639ec955400d801a008e10980508023000446f400d800a24ca000c00d075a01cc014800d003a051c0158011001a108c01180ad04ba095402b8001052e01a407689c08047008c0fe8ee5025e086408180ee805300a460c402b80d200440068185028e3b2c08883ad00e6007401a8029004a07f406b817b22b90046006825d0022291a00dc0730c96007400a8c19040e02b4012801b149a04e409d81fd03ae4a3c8f286f7010900460069101002200740158035147500ae03981470c96006e0128589015a005460c812f030e017c0fe81fb06b60aec8f282d080230034008801b218a260200dc00d0022096c4bf401184ba0036522800d05b2006c505801114e5006e0068a7303ca1cd408983490d16060451440118a4a1cd2006c1ad148a00340bf801102e202ea008c17f035a01cc16c8147084602bc00d807d071a004460780e9029d006e5348263181607f4699400d9296001600d800d000a00ac1bd8073005100ae00d800d028e0014053819b06f61ed401e40218186031a00dc00d00e600140a380a7033630643da8ca6801b003412e8005001a472474486cb00360c8c091809700422b8c96e862514160194019400d801a048c522400d824600141d78021012e0034325802f025a01e412d89811d9600340cd802b017a02d403582111d3500be0028263003a081c6ab402b800a029c01e402180aa025a00dc02b004200bc04b801b11bd00ae12e802f11f5008601788fb005e037c002802f04ba237c015816911fa029c2788021033a1a5c747869b0cc2010402285b903360d5419a80db06cd011600283af005e029c27883f9093a1b4c8ee88ca808300bc00280a7033602e42e3811d19410086017802104aa2302010c02f04ba237c08a88d30226037c0cd833504160414170927704ee3ddc010913d0d9a460c373402b816e00bc00280a709e2067434c868700e600ac00e8255140e0b1477280ad118211f4469403d993a0a8464d402f800a0dec017403384ae269a017c02f1cf601a2017c005014e009c82c83371e1a018c070808d01a219cc33a8e890d0e42341a38367058a0562014cc0d0542303a00ec2a71b060a9c6b882a100d9003e0d68c19181e192c060801d01e50016534800504b62642002c671001e29ac5348005218a2642007c029001e072c0dc816901ce03545a383c900dd00a6014800f00360014019803d005e2bba01fc07302b100f642b9101131d00ce52c8989218a296a017c6930e9e00bc19890c914b2)) (q (ReplayFast.packedGroup 2 0xe002803b024600060008007038605fc0078003035a0024023857d001601f400c9295035a05fc074400b801201cc0068003010202ac1d68028801301cc0008007045e003c004800302e2002c0098011023d004e0058001001e05c4004905905aa004600083eb000d002e0008007039e003c2318171035a) (ReplayFast.packedGroup 0 0x40018093012d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24782 : (runProg 6 (evenMask 217) (s24782,get4 s24782 0) p24782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h44 h60 h63 h64 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5638,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2036,Z6774,Z2036,Z2036⟩,⟨Z2997,Z7742,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z221 65),(R Z5008 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R (R Z5868 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2240,(R (R Z6943 u16 16) u80 80),Z2240,Z2240⟩,Z3430⟩,⟨⟨Z501,Z5210,Z501,Z501⟩,⟨(R u93 Z1484 93),Z6256,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7351,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3722⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5463 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4659 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1111 24),(R (R Z5692 u63 63) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2156,Z6801,Z2156,Z2156⟩,⟨(R u60 Z3067 60),(R Z7775 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z294 u72 72),Z5059,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1377,Z6012,Z1377,Z1377⟩,⟨(R u45 Z2306 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3489⟩,⟨⟨Z539,(R Z5237 u100 100),Z539,Z539⟩,⟨(R u29 Z1502 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3797⟩,⟨⟨(R Z748 u16 16),Z5501,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1815 u100 100),Z6588,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2682 49),(R (R Z7551 u44 44) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4730 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1196 u88 88),(R (R Z5742 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2178,(R Z6847 u64 64),Z2178,Z2178⟩,⟨Z3207,(R Z7801 u44 44),Z3207,Z3207⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z5114 u63 63) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1411,Z6106,Z1411,Z1411⟩,⟨(R u109 Z2328 109),(R (R Z7157 u44 44) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3575⟩,⟨⟨Z561,Z5298,Z561,Z561⟩,⟨(R u93 Z1534 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3868⟩,⟨⟨(R Z907 u20 20),(R (R Z5541 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1886 45),(R Z6644 u44 44),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7601,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4968,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R (R Z5824 u103 103) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,(R Z6867 u44 44),Z2218,Z2218⟩,⟨Z3335,(R (R Z7832 u44 44) u64 64),Z3335,Z3335⟩⟩,⟨⟨Z459,(R Z5150 u100 100),Z459,Z459⟩,⟨(R u84 Z1444 84),Z6156,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7267,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3649⟩,⟨⟨Z599,(R Z5433 u100 100),Z599,Z599⟩,⟨(R (R Z1629 u16 16) u64 64),Z6434,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4094⟩,⟨⟨(R u84 Z970 84),(R Z5582 u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u102 Z1971 102),(R Z6712 u64 64),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2927 113),(R Z7704 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4559 u100 100) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5646 u63 63) u127 127),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u8 Z2040 8),(R (R Z6783 u16 16) u80 80),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z3025 u63 63),(R Z7747 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1354,(R (R Z5971 u16 16) u80 80),Z1354,Z1354⟩,⟨Z2275,(R (R Z7021 u44 44) u64 64),Z2275,Z2275⟩,Z3437⟩,⟨⟨Z507,Z5216,Z507,Z507⟩,⟨(R u93 Z1488 93),Z6272,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,(R Z7376 u64 64),Z2467,Z2467⟩,Z3738⟩,⟨⟨(R Z693 u16 16),(R Z5481 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1736,Z6552,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4671 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5704 u63 63) u120 120) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2160 u44 44),Z6810,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7780 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u8 Z310 8),(R Z5069 u120 120),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1393,Z6024,Z1393,Z1393⟩,⟨(R u109 Z2315 109),Z7099,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3496⟩,⟨⟨Z544,(R (R Z5257 u63 63) u127 127),Z544,Z544⟩,⟨(R u29 Z1506 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3821⟩,⟨⟨(R Z773 u80 80),(R (R Z5508 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1822,(R Z6604 u44 44),Z1822,Z1822⟩,⟨Z2749,(R Z7565 u64 64),Z2749,Z2749⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4911 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1200,Z1200⟩,⟨Z2183,Z6851,Z2183,Z2183⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7808,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5125,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1416,Z6114,Z1416,Z1416⟩,⟨(R u45 Z2333 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩,⟨⟨Z567,(R Z5308 u120 120),Z567,Z567⟩,⟨(R u29 Z1554 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3876⟩,⟨⟨(R u84 Z922 84),(R Z5560 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u102 Z1953 102),Z6656,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7608,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4979,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,Z6874,Z2223,Z2223⟩,⟨Z3351,(R Z7851 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z478,(R (R (R Z5171 u63 63) u103 103) u127 127),Z478,Z478⟩,⟨Z1451,Z6184,Z1451,Z1451⟩,⟨(R u45 Z2384 45),Z7278,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3656⟩,⟨⟨Z606,Z5438,Z606,Z606⟩,⟨(R Z1654 u88 88),Z6496,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4114⟩,⟨⟨Z988,(R (R Z5597 u63 63) u127 127),Z988,Z988⟩,⟨(R u102 Z1975 102),Z6734,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u60 Z2959 60),(R Z7712 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4583 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z5655 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u8 Z2050 8),(R (R Z6787 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7758 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z264,(R (R Z5041 u63 63) u127 127),Z264,Z264⟩,⟨Z1358,Z5990,Z1358,Z1358⟩,⟨(R Z2291 u124 124),(R Z7061 u44 44),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3456⟩,⟨⟨Z511,(R (R Z5221 u63 63) u127 127),Z511,Z511⟩,⟨(R u93 Z1492 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,Z7383,Z2475,Z2475⟩,Z3760⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1765,Z6564,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4691 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),(R (R Z5728 u103 103) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2165,(R Z6817 u64 64),Z2165,Z2165⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7787,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z343,Z5090,Z343,Z343⟩,⟨Z1400,Z6064,Z1400,Z1400⟩,⟨(R u109 Z2319 109),(R Z7145 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3503⟩,⟨⟨Z548,Z5266,Z548,Z548⟩,⟨(R u29 Z1510 29),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5521,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z6616,Z1830,Z1830⟩,⟨(R u102 Z2777 102),Z7589,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4932,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2189,Z6857,Z2189,Z2189⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7814 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5136,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u60 Z1423 60),Z6134,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2356 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3619⟩,⟨⟨(R Z586 u16 16),Z5420,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1567 29),Z6412,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3881⟩,⟨⟨Z927,(R (R (R Z5565 u63 63) u103 103) u127 127),Z927,Z927⟩,⟨(R u102 Z1960 102),(R Z6670 u64 64),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u24 Z2847 24),(R Z7614 u44 44),(R u24 Z2847 24),(R u24 Z2847 24)⟩,Z4426⟩⟩,⟨⟨⟨Z141,Z4986,Z141,Z141⟩,⟨Z1322,(R Z5848 u120 120),Z1322,Z1322⟩,⟨Z2230,(R Z6880 u64 64),Z2230,Z2230⟩,Z3366⟩,⟨⟨Z489,(R Z5179 u120 120),Z489,Z489⟩,⟨(R u29 Z1468 29),(R Z6208 u44 44),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3708⟩,⟨⟨(R Z613 u80 80),(R Z5446 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6512,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4130⟩,⟨⟨(R u84 Z1023 84),(R Z5610 u100 100),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1987,Z6751,Z1987,Z1987⟩,⟨Z2979,(R Z7731 u64 64),Z2979,Z2979⟩,Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4627 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1099 24),(R (R Z5662 u63 63) u127 127),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3051 u127 127),Z7770,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z290,(R (R Z5050 u63 63) u127 127),Z290,Z290⟩,⟨Z1368,Z5998,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3463⟩,⟨⟨Z522,(R Z5231 u120 120),Z522,Z522⟩,⟨(R u93 Z1497 93),(R (R Z6307 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),(R Z7397 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3764⟩,⟨⟨Z722,Z5494,Z722,Z722⟩,⟨Z1791,(R Z6576 u44 44),Z1791,Z1791⟩,⟨Z2628,Z7534,Z2628,Z2628⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4714 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1158 24),Z5736,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2174,(R Z6841 u44 44),Z2174,Z2174⟩,⟨Z3183,(R Z7796 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5107 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1407,Z6088,Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R Z7152 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨Z556,(R Z5287 u103 103),Z556,Z556⟩,⟨(R u93 Z1530 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1839 u44 44),(R Z6628 u64 64),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2787,(R Z7596 u64 64),Z2787,Z2787⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4960,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1216 24),(R (R Z5819 u103 103) u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2212 u44 44),(R Z6862 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R Z7820 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z441 65),Z5142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1432 60),(R Z6142 u44 44),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7257,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3639⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5426,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1590 93),Z6420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4062⟩,⟨⟨(R Z958 u20 20),Z5572,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u102 Z1966 102),Z6696,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u24 Z2859 24),(R Z7622 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩,Z4443⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5001 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1330,(R (R Z5856 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2236,(R (R Z6932 u16 16) u80 80),Z2236,Z2236⟩,Z3412⟩,⟨⟨Z497,(R Z5188 u120 120),Z497,Z497⟩,⟨(R u29 Z1475 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R (R (R Z7300 u16 16) u44 44) u80 80),Z2435,Z2435⟩,Z3716⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5456 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6528,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4151 u100 100)⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2001,Z6760,Z2001,Z2001⟩,⟨(R Z2993 u124 124),Z7735,(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4529⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4550 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5639 u120 120),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u8 Z2037 8),(R (R Z6779 u16 16) u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2998 u124 124),Z7743,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z5010,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1349,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1349,Z1349⟩,⟨Z2241,(R (R Z6944 u16 16) u80 80),Z2241,Z2241⟩,Z3432⟩,⟨⟨Z503,Z5211,Z503,Z503⟩,⟨(R u93 Z1485 93),Z6260,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7359,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5469 u100 100) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z6540,Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z5694 u120 120),Z1114,Z1114⟩,⟨(R Z2157 u44 44),Z6802,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7776 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z300,Z5060,Z300,Z300⟩,⟨Z1380,Z6014,Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3491⟩,⟨⟨Z541,Z5245,Z541,Z541⟩,⟨(R u29 Z1503 29),(R (R Z6313 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2495 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3799⟩,⟨⟨Z750,(R (R Z5502 u63 63) u127 127),Z750,Z750⟩,⟨(R Z1817 u103 103),Z6592,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),Z7552,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4239 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4731 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1197 u88 88),(R (R Z5746 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2179,Z6848,Z2179,Z2179⟩,⟨Z3208,(R (R Z7802 u44 44) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5116,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1412,Z6108,Z1412,Z1412⟩,⟨Z2329,Z7158,Z2329,Z2329⟩,Z3579⟩,⟨⟨Z562,(R Z5299 u120 120),Z562,Z562⟩,⟨(R u93 Z1535 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3873⟩,⟨⟨Z908,(R (R Z5547 u100 100) u120 120),Z908,Z908⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6648 u44 44),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7604 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4973,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2219,(R (R Z6868 u44 44) u64 64),Z2219,Z2219⟩,⟨Z3337,(R Z7836 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z471,(R (R (R Z5156 u63 63) u100 100) u127 127),Z471,Z471⟩,⟨Z1445,Z6172,Z1445,Z1445⟩,⟨(R u109 Z2365 109),(R Z7271 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3651⟩,⟨⟨Z600,(R Z5435 u103 103),Z600,Z600⟩,⟨Z1639,Z6436,Z1639,Z1639⟩,⟨(R u113 Z2553 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4095⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u102 Z1972 102),(R (R Z6716 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2933 113),Z7707,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4560 u100 100) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2047,(R (R Z6784 u16 16) u80 80),Z2047,Z2047⟩,⟨Z3041,(R Z7748 u44 44),Z3041,Z3041⟩⟩,⟨⟨Z244,(R Z5030 u103 103),Z244,Z244⟩,⟨Z1355,Z5976,Z1355,Z1355⟩,⟨Z2281,Z7022,Z2281,Z2281⟩,Z3451⟩,⟨⟨Z508,Z5217,Z508,Z508⟩,⟨(R u93 Z1489 93),Z6280,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2469,(R Z7378 u44 44),Z2469,Z2469⟩,Z3756⟩,⟨⟨(R Z694 u16 16),(R Z5482 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1737 u38 38),Z6554,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2612 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4674,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R (R Z5707 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2161,(R Z6811 u44 44),Z2161,Z2161⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7781 u44 44) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z314,Z5071,Z314,Z314⟩,⟨Z1394,(R Z6026 u64 64),Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R Z7100 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3498⟩,⟨⟨Z545,(R Z5260 u103 103),Z545,Z545⟩,⟨(R u29 Z1507 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3823⟩,⟨⟨(R Z774 u80 80),Z5510,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1824,Z6608,Z1824,Z1824⟩,⟨(R Z2757 u38 38),Z7580,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4915,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1203 24),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2184,Z6853,Z2184,Z2184⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7809,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z5126 u63 63) u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u60 Z1417 60),Z6118,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2335 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3614⟩,⟨⟨Z568,(R (R (R Z5309 u63 63) u120 120) u127 127),Z568,Z568⟩,⟨(R u29 Z1555 29),Z6358,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3877⟩,⟨⟨(R u84 Z923 84),(R Z5561 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u102 Z1954 102),Z6660,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7609,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1304,Z1304⟩,⟨Z2224,Z6875,Z2224,Z2224⟩,⟨Z3352,(R Z7852 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z483,(R Z5174 u120 120),Z483,Z483⟩,⟨(R u84 Z1453 84),Z6196,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2386 45),Z7280,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3680⟩,⟨⟨Z607,Z5441,Z607,Z607⟩,⟨(R Z1655 u80 80),Z6500,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4115⟩,⟨⟨(R u84 Z1017 84),Z5601,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1976 102),Z6743,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u60 Z2962 60),(R Z7715 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R Z6788 u16 16) u80 80),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7762 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z281,Z5042,Z281,Z281⟩,⟨Z1359,Z5992,Z1359,Z1359⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7068 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3458⟩,⟨⟨Z512,Z5224,Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2478,(R Z7387 u64 64),Z2478,Z2478⟩,Z3761⟩,⟨⟨(R Z719 u80 80),Z5489,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1770,(R Z6568 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4702,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R Z5730 u103 103),Z1148,Z1148⟩,⟨Z2166,Z6831,Z2166,Z2166⟩,⟨Z3158,Z7788,Z3158,Z3158⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z5101 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1401,Z6068,Z1401,Z1401⟩,⟨(R u109 Z2320 109),Z7147,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505⟩,⟨⟨Z550,(R (R Z5267 u63 63) u127 127),Z550,Z550⟩,⟨(R u93 Z1527 93),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3855⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5522 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,Z6620,Z1831,Z1831⟩,⟨(R u102 Z2779 102),(R Z7590 u44 44),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4936 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1210 24),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2209,Z6858,Z2209,Z2209⟩,⟨Z3317,(R Z7816 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z406,(R (R Z5137 u63 63) u127 127),Z406,Z406⟩,⟨Z1425,Z6136,Z1425,Z1425⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7200 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3620⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z5423 u103 103),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1580 93),Z6414,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4050⟩,⟨⟨Z934,Z5566,Z934,Z934⟩,⟨(R u102 Z1961 102),Z6676,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u24 Z2850 24),(R Z7616 u44 44),(R u24 Z2850 24),(R u24 Z2850 24)⟩,Z4427⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4990 u63 63) u127 127),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1323,(R (R (R Z5849 u63 63) u120 120) u127 127),Z1323,Z1323⟩,⟨Z2231,(R Z6882 u64 64),Z2231,Z2231⟩,Z3392⟩,⟨⟨Z491,Z5181,Z491,Z491⟩,⟨(R u29 Z1471 29),Z6212,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3710⟩,⟨⟨(R Z614 u80 80),Z5449,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4131⟩,⟨⟨(R u84 Z1024 84),(R (R Z5613 u100 100) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1996,Z6755,Z1996,Z1996⟩,⟨Z2989,(R Z7732 u64 64),Z2989,Z2989⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4635 u103 103) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1106 24),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u109 Z2122 109),Z6793,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),Z7771,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1369,Z6000,Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3464⟩,⟨⟨Z528,Z5233,Z528,Z528⟩,⟨(R u93 Z1498 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2485 u80 80),(R (R Z7401 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3765⟩,⟨⟨Z724,(R Z5495 u120 120),Z724,Z724⟩,⟨(R (R Z1812 u100 100) u103 103),Z6580,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u60 Z2645 60),Z7535,(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4715 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5737 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2175,Z6842,Z2175,Z2175⟩,⟨Z3195,(R Z7797 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5108,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1408,Z6092,Z1408,Z1408⟩,⟨(R u109 Z2324 109),(R Z7153 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩,⟨⟨Z557,(R (R Z5288 u103 103) u120 120),Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3863⟩,⟨⟨Z883,Z5535,Z883,Z883⟩,⟨(R Z1840 u44 44),(R Z6632 u44 44),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2797,Z7597,Z2797,Z2797⟩,(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4962 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5821 u103 103),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z2213 u44 44),(R Z6863 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3328,(R Z7821 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z446 65),(R Z5144 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z6148,Z1440,Z1440⟩,⟨(R u109 Z2361 109),(R Z7258 u44 44),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3641⟩,⟨⟨Z593,(R Z5427 u120 120),Z593,Z593⟩,⟨(R u93 Z1591 93),(R Z6424 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4070⟩,⟨⟨(R Z959 u20 20),(R Z5573 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u102 Z1967 102),(R Z6700 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2861 u64 64),Z7689,(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4446⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z5004 u103 103),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1335,(R (R (R Z5859 u63 63) u120 120) u127 127),Z1335,Z1335⟩,⟨Z2237,(R (R Z6938 u16 16) u80 80),Z2237,Z2237⟩,Z3417⟩,⟨⟨Z498,(R (R (R Z5189 u63 63) u120 120) u127 127),Z498,Z498⟩,⟨(R u29 Z1476 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3718⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5458,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6532 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4159 u103 103)⟩,⟨⟨(R u84 Z1031 84),Z5633,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2002,Z6761,Z2002,Z2002⟩,⟨(R Z2994 u124 124),Z7738,(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4551 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1039 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2038,(R (R Z6780 u16 16) u80 80),Z2038,Z2038⟩,⟨Z2999,Z7744,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5011 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1352,Z5968,Z1352,Z1352⟩,⟨Z2269,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2269,Z2269⟩,Z3433⟩,⟨⟨Z504,(R Z5214 u103 103),Z504,Z504⟩,⟨(R u93 Z1486 93),Z6262,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7370 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3735⟩,⟨⟨Z671,(R Z5471 u100 100),Z671,Z671⟩,⟨(R Z1734 u38 38),(R Z6544 u44 44),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2603 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4667,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R (R Z5697 u63 63) u127 127),Z1140,Z1140⟩,⟨(R Z2158 u44 44),Z6803,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7777 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u8 Z308 8),Z5062,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1383,Z6016,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3493⟩,⟨⟨Z542,(R (R Z5246 u63 63) u127 127),Z542,Z542⟩,⟨(R u29 Z1504 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3813⟩,⟨⟨(R Z771 u80 80),(R Z5504 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1819,Z6596,Z1819,Z1819⟩,⟨Z2731,(R Z7556 u64 64),Z2731,Z2731⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4904,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5749 u63 63) u120 120) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,(R Z6849 u44 44),Z2180,Z2180⟩,⟨Z3209,Z7803,Z3209,Z3209⟩⟩,⟨⟨(R u8 Z360 8),(R Z5117 u100 100),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1413,(R (R Z6110 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u45 Z2330 45),(R Z7162 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨Z563,(R (R Z5302 u63 63) u127 127),Z563,Z563⟩,⟨(R u93 Z1536 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2521 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3874⟩,⟨⟨(R u84 Z920 84),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6650 u44 44) u64 64),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7605 u44 44),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4975 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,Z6869,Z2220,Z2220⟩,⟨Z3339,(R Z7841 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z472,(R Z5166 u103 103),Z472,Z472⟩,⟨(R u84 Z1447 84),(R (R Z6173 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2382,(R Z7273 u44 44),Z2382,Z2382⟩,Z3652⟩,⟨⟨Z601,Z5436,Z601,Z601⟩,⟨Z1645,Z6440,Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4106 u120 120)⟩,⟨⟨Z979,(R (R Z5586 u63 63) u127 127),Z979,Z979⟩,⟨(R u102 Z1973 102),Z6726,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2946,Z7708,Z2946,Z2946⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4563 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u8 Z2048 8),(R (R Z6785 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3045,(R Z7749 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z247,(R Z5031 u103 103),Z247,Z247⟩,⟨Z1356,Z5978,Z1356,Z1356⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7026 u64 64),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3452⟩,⟨⟨Z509,(R Z5218 u120 120),Z509,Z509⟩,⟨(R u93 Z1490 93),Z6284,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2472,(R Z7381 u44 44),Z2472,Z2472⟩,Z3758⟩,⟨⟨(R Z695 u16 16),(R (R Z5484 u103 103) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u102 Z1756 102),Z6556,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2613 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z5716 u63 63) u100 100) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2162 u44 44),Z6813,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7782,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z320,(R (R Z5072 u63 63) u127 127),Z320,Z320⟩,⟨Z1395,(R Z6028 u64 64),Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R Z7138 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3500⟩,⟨⟨Z546,Z5261,Z546,Z546⟩,⟨(R u29 Z1508 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3829⟩,⟨⟨Z776,Z5515,Z776,Z776⟩,⟨Z1825,Z6612,Z1825,Z1825⟩,⟨(R u102 Z2768 102),(R Z7581 u44 44),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4920 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5772 u100 100),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2185,(R Z6855 u64 64),Z2185,Z2185⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7811 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5127,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1419,Z6120,Z1419,Z1419⟩,⟨(R u45 Z2336 45),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3615⟩,⟨⟨Z573,(R (R Z5312 u63 63) u127 127),Z573,Z573⟩,⟨(R u29 Z1556 29),Z6388,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3878⟩,⟨⟨(R u84 Z924 84),(R (R Z5562 u103 103) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u102 Z1956 102),Z6664,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u24 Z2844 24),(R Z7611 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4981 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5845,Z1307,Z1307⟩,⟨Z2225,(R Z6877 u64 64),Z2225,Z2225⟩,Z3357⟩,⟨⟨Z486,Z5176,Z486,Z486⟩,⟨(R u84 Z1456 84),Z6200,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2393 45),(R Z7282 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3684⟩,⟨⟨Z611,(R (R Z5442 u63 63) u127 127),Z611,Z611⟩,⟨(R (R Z1656 u80 80) u88 88),Z6504,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u84 Z1018 84),Z5606,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1983,(R Z6747 u64 64),Z1983,Z1983⟩,⟨Z2965,(R Z7716 u44 44),Z2965,Z2965⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R Z5659 u120 120),Z1095,Z1095⟩,⟨(R u45 Z2084 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3049 u124 124),(R Z7765 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z5046 u63 63) u127 127),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1360,Z5994,Z1360,Z1360⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3460⟩,⟨⟨Z518,Z5229,Z518,Z518⟩,⟨(R u93 Z1495 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2482,Z7393,Z2482,Z2482⟩,Z3762⟩,⟨⟨(R Z720 u80 80),Z5492,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1788,Z6570,Z1788,Z1788⟩,⟨(R u113 Z2617 113),(R Z7530 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4706 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2170,Z6839,Z2170,Z2170⟩,⟨(R Z3181 u64 64),(R Z7793 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5103,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1404,Z6070,Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z7148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3506⟩,⟨⟨Z551,(R (R (R Z5276 u63 63) u100 100) u127 127),Z551,Z551⟩,⟨(R u93 Z1528 93),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3857⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5528 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,Z6624,Z1834,Z1834⟩,⟨(R u102 Z2780 102),Z7592,(R u102 Z2780 102),(R u102 Z2780 102)⟩,(R Z4331 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4955,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R Z2210 u44 44),Z6859,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z7817 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z408 1),(R Z5140 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1426 60),Z6138,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2358 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3632⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5424,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1581 93),Z6416,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4051⟩,⟨⟨Z936,(R Z5568 u120 120),Z936,Z936⟩,⟨(R u102 Z1962 102),Z6680,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u24 Z2853 24),(R (R Z7617 u44 44) u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4991,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1327,(R (R Z5852 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2232,(R Z6883 u64 64),Z2232,Z2232⟩,Z3394⟩,⟨⟨Z492,(R (R Z5182 u63 63) u127 127),Z492,Z492⟩,⟨(R u29 Z1472 29),Z6224,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2412 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3712⟩,⟨⟨(R Z616 u80 80),(R Z5450 u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6520,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4138⟩,⟨⟨(R u84 Z1025 84),(R Z5615 u100 100),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1998,Z6756,Z1998,Z1998⟩,⟨Z2990,Z7733,Z2990,Z2990⟩,(R (R Z4511 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4643 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),(R (R Z5683 u103 103) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2133,Z6797,Z2133,Z2133⟩,⟨(R u60 Z3056 60),Z7772,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z5056 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1370,(R Z6004 u44 44),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩,⟨⟨Z531,(R (R Z5234 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1499 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2486 u80 80),(R (R Z7402 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3793⟩,⟨⟨(R Z746 u16 16),(R (R Z5498 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6584,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2651 u20 20),Z7536,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z5738,Z1193,Z1193⟩,⟨Z2176,Z6843,Z2176,Z2176⟩,⟨Z3197,(R Z7798 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u8 Z354 8),Z5109,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,Z6096,Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R Z7154 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3569⟩,⟨⟨Z559,(R (R (R Z5291 u63 63) u103 103) u127 127),Z559,Z559⟩,⟨(R u93 Z1532 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3864⟩,⟨⟨(R Z905 u20 20),(R Z5538 u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1843 u44 44),(R Z6636 u44 44),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2809 u63 63),(R Z7598 u44 44),(R Z2809 u63 63),(R Z2809 u63 63)⟩,(R Z4355 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4965 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R Z2214 u44 44),(R Z6864 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3331,(R (R Z7822 u44 44) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z447 65),Z5146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),Z6152,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2362 109),Z7260,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3642⟩,⟨⟨Z594,Z5429,Z594,Z594⟩,⟨(R u93 Z1593 93),Z6428,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4083 u100 100)⟩,⟨⟨(R Z960 u20 20),(R (R Z5576 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 Z1968 102),Z6704,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2895 49),Z7697,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5005,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1345,(R (R Z5862 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2238,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2238,Z2238⟩,Z3424⟩,⟨⟨Z499,(R (R Z5192 u63 63) u127 127),Z499,Z499⟩,⟨(R u29 Z1479 29),Z6238,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7305 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5459,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6534,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4162⟩,⟨⟨(R u84 Z1035 84),Z5636,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2030,(R Z6763 u64 64),Z2030,Z2030⟩,⟨(R Z2995 u124 124),(R Z7740 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4538 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4558 u100 100) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5645,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u8 Z2039 8),(R (R Z6782 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u60 Z3009 60),Z7745,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z5014 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R (R Z5970 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2272,(R Z7017 u44 44),Z2272,Z2272⟩,Z3434⟩,⟨⟨Z506,Z5215,Z506,Z506⟩,⟨(R u93 Z1487 93),(R Z6268 u44 44),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2466,Z7372,Z2466,Z2466⟩,Z3737⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5472 u63 63) u100 100) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1735 u38 38),Z6548,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2604 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4183⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4670 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R (R Z5701 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2159 u44 44),(R Z6805 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7778 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u8 Z309 8),Z5066,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1389,Z6020,Z1389,Z1389⟩,⟨(R u109 Z2314 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3495⟩,⟨⟨Z543,(R Z5254 u120 120),Z543,Z543⟩,⟨(R u29 Z1505 29),(R (R Z6315 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2502 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3818⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5505 u63 63) u120 120) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1821,(R Z6600 u64 64),Z1821,Z1821⟩,⟨Z2734,(R Z7563 u64 64),Z2734,Z2734⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z4910,Z88,Z88⟩,⟨(R Z1199 u88 88),(R (R Z5752 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,Z6850,Z2182,Z2182⟩,⟨Z3306,(R Z7807 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5121,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1414,(R (R Z6112 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3594⟩,⟨⟨Z565,(R (R Z5306 u63 63) u127 127),Z565,Z565⟩,⟨Z1553,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1553,Z1553⟩,⟨Z2522,(R (R (R Z7446 u16 16) u44 44) u80 80),Z2522,Z2522⟩,Z3875⟩,⟨⟨(R u84 Z921 84),(R Z5559 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u102 Z1951 102),(R (R Z6652 u44 44) u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7607,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4978 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R (R Z5833 u103 103) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2222,(R Z6873 u64 64),Z2222,Z2222⟩,⟨Z3341,(R Z7842 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z475,(R (R Z5168 u103 103) u120 120),Z475,Z475⟩,⟨(R u84 Z1450 84),(R (R Z6174 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2383 45),(R (R Z7277 u44 44) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3653⟩,⟨⟨Z605,Z5437,Z605,Z605⟩,⟨(R (R Z1653 u80 80) u88 88),Z6444,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4107 u120 120)⟩,⟨⟨Z980,Z5587,Z980,Z980⟩,⟨(R u102 Z1974 102),(R (R Z6733 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u60 Z2958 60),(R Z7711 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4574 u100 100) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z5653 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u8 Z2049 8),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7753 u44 44) u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u8 Z261 8),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1357,Z5980,Z1357,Z1357⟩,⟨(R Z2290 u100 100),(R Z7052 u64 64),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3454⟩,⟨⟨Z510,Z5220,Z510,Z510⟩,⟨(R u93 Z1491 93),Z6288,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,(R (R Z7382 u44 44) u64 64),Z2473,Z2473⟩,Z3759⟩,⟨⟨Z696,(R Z5486 u103 103),Z696,Z696⟩,⟨(R Z1762 u100 100),Z6560,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2614 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4195⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4690 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R Z5725 u103 103),Z1146,Z1146⟩,⟨Z2164,Z6815,Z2164,Z2164⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7786 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z340,Z5088,Z340,Z340⟩,⟨Z1396,(R (R Z6042 u16 16) u80 80),Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R Z7144 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3501⟩,⟨⟨Z547,(R Z5264 u120 120),Z547,Z547⟩,⟨(R u29 Z1509 29),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5520 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z6614,Z1828,Z1828⟩,⟨(R u102 Z2770 102),(R Z7587 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4926,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1205 24),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2187,(R Z6856 u44 44),Z2187,Z2187⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7813,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5131,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u60 Z1420 60),Z6130,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2339 45),(R (R Z7198 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3618⟩,⟨⟨Z579,Z5419,Z579,Z579⟩,⟨(R u29 Z1565 29),Z6408,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3879⟩,⟨⟨Z926,(R Z5564 u103 103),Z926,Z926⟩,⟨(R u102 Z1957 102),Z6668,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2846,(R Z7613 u44 44),Z2846,Z2846⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4985,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R (R Z5846 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2229,Z6878,Z2229,Z2229⟩,Z3359⟩,⟨⟨Z488,(R (R Z5177 u63 63) u127 127),Z488,Z488⟩,⟨(R Z1462 u124 124),Z6202,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2395 45),(R Z7291 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3707⟩,⟨⟨(R Z612 u80 80),Z5443,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6508 u44 44),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2575,Z2575⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1984,Z6750,Z1984,Z1984⟩,⟨Z2978,(R Z7722 u64 64),Z2978,Z2978⟩,(R Z4498 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4623 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1096 24),Z5661,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z2110 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7769 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u102 Z283 102),Z5049,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1363,Z5996,Z1363,Z1363⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7071 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3462⟩,⟨⟨Z519,Z5230,Z519,Z519⟩,⟨(R u93 Z1496 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2483 u80 80),(R Z7394 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3763⟩,⟨⟨(R Z721 u80 80),(R (R Z5493 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1789,Z6572,Z1789,Z1789⟩,⟨Z2626,(R Z7532 u44 44),Z2626,Z2626⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4707 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1155 24),(R Z5734 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2171,Z6840,Z2171,Z2171⟩,⟨(R Z3182 u64 64),(R Z7795 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5104,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,Z6072,Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R Z7151 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3563⟩,⟨⟨Z555,(R Z5285 u103 103),Z555,Z555⟩,⟨(R u93 Z1529 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R Z6626 u64 64),Z1837,Z1837⟩,⟨(R Z2782 u120 120),Z7593,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4958 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2211 u44 44),Z6860,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3319,(R Z7818 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z434 65),Z5141,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1429 60),Z6140,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2359 109),Z7245,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5425,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1582 93),Z6418,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4055⟩,⟨⟨(R Z957 u20 20),(R (R Z5571 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z1963 102),Z6692,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u24 Z2856 24),Z7618,(R u24 Z2856 24),(R u24 Z2856 24)⟩,Z4442⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4997,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1329,(R Z5853 u120 120),Z1329,Z1329⟩,⟨Z2235,(R (R Z6886 u16 16) u80 80),Z2235,Z2235⟩,Z3395⟩,⟨⟨Z496,(R (R Z5186 u63 63) u127 127),Z496,Z496⟩,⟨(R u29 Z1473 29),Z6228,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3715⟩,⟨⟨(R Z617 u80 80),(R (R Z5453 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6524,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4146⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1999,Z6759,Z1999,Z1999⟩,⟨Z2991,(R Z7734 u44 44),Z2991,Z2991⟩,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2136,(R Z6799 u44 44),Z2136,Z2136⟩,⟨(R u60 Z3061 60),Z7773,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u102 Z293 102),Z5058,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1374,Z6008,Z1374,Z1374⟩,⟨(R u45 Z2302 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3488⟩,⟨⟨Z536,Z5236,Z536,Z536⟩,⟨(R u29 Z1501 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2487 u80 80),(R (R Z7403 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3794⟩,⟨⟨(R Z747 u16 16),(R Z5499 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6586,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7538 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u88 88),(R Z5739 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,Z6845,Z2177,Z2177⟩,⟨Z3205,(R Z7799 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5111 u120 120),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1410,Z6102,Z1410,Z1410⟩,⟨(R u109 Z2326 109),(R Z7156 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨Z560,(R (R Z5297 u63 63) u127 127),Z560,Z560⟩,⟨(R u93 Z1533 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3866⟩,⟨⟨(R Z906 u20 20),Z5540,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1871,(R Z6640 u44 44),Z1871,Z1871⟩,⟨Z2810,Z7600,Z2810,Z2810⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4967,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z5823 u103 103),Z1254,Z1254⟩,⟨Z2217,(R Z6865 u44 44),Z2217,Z2217⟩,⟨Z3333,(R Z7830 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z455,(R (R Z5147 u63 63) u127 127),Z455,Z455⟩,⟨Z1442,Z6154,Z1442,Z1442⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7264 u64 64),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3644⟩,⟨⟨Z595,(R (R Z5430 u63 63) u127 127),Z595,Z595⟩,⟨Z1606,Z6432,Z1606,Z1606⟩,⟨(R u113 Z2551 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4091 u103 103)⟩,⟨⟨(R u84 Z967 84),(R (R Z5580 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u102 Z1969 102),(R Z6708 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2921 113),(R Z7698 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4454 u120 120)⟩⟩,⟨⟨⟨Z218,Z5006,Z218,Z218⟩,⟨Z1347,(R (R (R Z5865 u63 63) u120 120) u127 127),Z1347,Z1347⟩,⟨Z2239,(R (R Z6941 u16 16) u80 80),Z2239,Z2239⟩,Z3427⟩,⟨⟨Z500,Z5208,Z500,Z500⟩,⟨(R u29 Z1483 29),Z6252,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3721⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6536,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4163⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5637 u63 63) u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2035,(R Z6772 u44 44),Z2035,Z2035⟩,⟨(R Z2996 u124 124),(R Z7741 u44 44),(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24782 ok24782)
