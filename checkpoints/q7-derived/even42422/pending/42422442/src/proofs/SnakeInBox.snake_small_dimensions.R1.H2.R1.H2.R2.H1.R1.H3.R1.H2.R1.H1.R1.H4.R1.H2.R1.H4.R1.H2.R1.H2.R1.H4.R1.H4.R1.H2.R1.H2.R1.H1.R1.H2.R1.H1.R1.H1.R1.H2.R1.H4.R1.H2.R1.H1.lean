import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s36991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 140754334384208) (lf 57349)) (node (lf 88859811120682653817520134) (lf 138551552344142) (lf 7969885242734605287460) (lf 88859811120682653817520134)) (node (lf 5167996939) (lf 8265060166213724373022) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 15033172032) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3539321) (lf 7305793435686459179020) (lf 1155085)) (node (lf 7583686701) (lf 6715389541134645952528) (lf 7674728341350577111096) (lf 7583686701)) (node (lf 132506252353681) (lf 138546787123240) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298240007368015970476) (lf 747682759690207244) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14026940559) (lf 878296495940796446) (lf 8560181040999756775438) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 711654508266242076) (lf 1153051260133146692) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 8855401020266358947884) (lf 53332287348821) (lf 53332287348821)) (node (lf 1103514964915290292) (lf 1044920335634071572) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118759605059732) (lf 107214061289518) (lf 7231862349700968775702) (lf 118759605059732)) (node (lf 12684992669) (lf 123155772080156) (lf 9076861061328427384936) (lf 12684992669)) (node (lf 6510338079) (lf 918833285265195060) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 882806692436803640) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3178833) (lf 140754334580840) (lf 1335435)) (node (lf 7046766629) (lf 1080987063388209187) (lf 8781623046772594769956) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 117658348077086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 1080981565829988424) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 878288798419763216) (lf 8560226075896518934540) (lf 95118293082253)) (node (lf 7583834129) (lf 810727102059282448) (lf 8560226100085774745656) (lf 7583834129)) (node (lf 64327403610181) (lf 639016) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 1071941932861472780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645083369476) (lf 963877533244899358) (lf 9076842997451894620174) (lf 10182981059645083369476)) (node (lf 1515577) (lf 10469310492) (lf 9002983994349209714758) (lf 1515577)) (node (lf 778333) (lf 954858784151830574) (lf 778333) (lf 778333)) (node (lf 7986913337) (lf 1130522263792844822) (lf 7986913337) (lf 7986913337))) (node (node (lf 8117414155484147122316) (lf 1135014320561684532) (lf 7674728322658879438870) (lf 8117414155484147122316)) (node (lf 565315) (lf 1134993975837786142) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 1008906378532094006) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391773) (lf 891820486613844036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 140753863868443) (lf 13221601413)) (node (lf 59926403915789) (lf 7526974222785304559632) (lf 8781478932684030279718) (lf 59926403915789)) (node (lf 61028331806791) (lf 1008900880973791272) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 131955086458956) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 1008895936393117712) (lf 6051198666989325418510) (lf 43433863553039)) (node (lf 29140480991253) (lf 954842291477413904) (lf 9076897063737167347768) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 810742495222071340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 882783600545136654) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 10939334696) (lf 8560036929110215540756) (lf 1237015)) (node (lf 417835) (lf 98966515908636) (lf 8560262142076933308496) (lf 417835)) (node (lf 1827019) (lf 1080959575597367342) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 1130512369127571492) (lf 2056427) (lf 2056427))) (node (node (lf 6509797393) (lf 117660831105088) (lf 9076843001849941131286) (lf 6509797393)) (node (lf 117111747289221) (lf 9297942726354516951070) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 123157516910646) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 140750642962500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 7674584201973245181964) (lf 11208351879)) (node (lf 7449468967) (lf 8264852992934283558928) (lf 9002947947960004640806) (lf 7449468967)) (node (lf 53331750412305) (lf 98960878764072) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 131955623329876) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206245908618) (lf 918841536836894748) (lf 7969741115451901263886) (lf 783713206245908618)) (node (lf 134702859460757) (lf 1134986279256702992) (lf 9076734940747651481668) (lf 134702859460757)) (node (lf 103367511405016791359471638) (lf 94563235069996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 1130538755930636302) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 107213927071788) (lf 8707754996888236507156) (lf 118208171532435)) (node (lf 2056363) (lf 10469572636) (lf 9076897076931306881104) (lf 2056363)) (node (lf 6241820701) (lf 819754093462863924) (lf 6241820701) (lf 6241820701)) (node (lf 17249042672) (lf 891803996086911014) (lf 17249042672) (lf 17249042672))) (node (node (lf 88255274414894044227608610) (lf 589891) (lf 7305739405685070168100) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 86866250956830) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693637) (lf 116553870327872) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 972891879123910736) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 1130533263338471512) (lf 286739)) (node (lf 127005338427527) (lf 1008922871206674499) (lf 9002902910864219226148) (lf 127005338427527)) (node (lf 1053954476615417994) (lf 954849988058923038) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 112155421147208) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3391869) (lf 8707745985290935238668) (lf 42334217805837)) (node (lf 4362461201) (lf 7822194185559232315408) (lf 8781532985775163473976) (lf 4362461201)) (node (lf 131956429430928) (lf 116553870278696) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856700463) (lf 882790748511567884) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1153030365788028942) (lf 1543675923)) (node (lf 101717107859607) (lf 86871887822876) (lf 1153055658179723332) (lf 101717107859607)) (node (lf 6510288983) (lf 123156845821996) (lf 6510288983) (lf 6510288983)) (node (lf 7986798679) (lf 140754333892628) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302683) (lf 1080959579020197934) (lf 8560027923010472411158) (lf 1302683)) (node (lf 4362592311) (lf 774706000279437342) (lf 9076897090125446414440) (lf 4362592311)) (node (lf 15101321431) (lf 8265096207105371308084) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 936849887965347896) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1130537662727225452) (lf 1409392645)) (node (lf 3154485291) (lf 15033172035) (lf 8707908128071660404772) (lf 3154485291)) (node (lf 130305886871693) (lf 9298239963929923944478) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 15033172040) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 810727102260609040) (lf 8560262104693537964044) (lf 112710479093893)) (node (lf 11216124835161132302352) (lf 8264952072126085890064) (lf 1153035866164822072) (lf 11216124835161132302352)) (node (lf 102762974726248130400632900) (lf 14362001448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 1107970729880502284) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339626131) (lf 1080953531370700830) (lf 1153052356020912142) (lf 99516339626131)) (node (lf 35737953558569) (lf 7527046286976412385308) (lf 8781695123058330501190) (lf 35737953558569)) (node (lf 778323) (lf 11677466670) (lf 778323) (lf 778323)) (node (lf 7852597337) (lf 1130533258909286422) (lf 7852597337) (lf 7852597337))) (node (node (lf 855771350710796430) (lf 963870386754863158) (lf 9076680872263355498518) (lf 855771350710796430)) (node (lf 1614019) (lf 774706001621647390) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 100060793208886) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522845) (lf 972885282054144068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3490139) (lf 7231763265011608305676) (lf 1105927)) (node (lf 130304812884133) (lf 9297861653864642740240) (lf 7305793449980110340134) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 819750793317302312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1080987063388209230) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723237347941498886) (lf 10939924496) (lf 7969669057857863204878) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 1134986279256588304) (lf 7969885260326791331908) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 98967589650476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 936833944174329870) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10256777031044682629126) (lf 123156241842216) (lf 7969822183543728963604) (lf 10256777031044682629126)) (node (lf 1548467) (lf 85766739329052) (lf 9076770976141740277840) (lf 1548467)) (node (lf 2056403) (lf 8265096203806836424750) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675216444) (lf 1130531060825522212) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1297089471254331408) (lf 131952334995520) (lf 9076897045045469675542) (lf 1297089471254331408)) (node (lf 1026937276495052932) (lf 7527082316872943042590) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 5235081280) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 972886381565771846) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 1153011673955860492) (lf 13356032135)) (node (lf 96218744414351) (lf 774698303698042896) (lf 9076770953051996094502) (lf 96218744414351)) (node (lf 62128917192781) (lf 100059853537320) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 131955757547606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973581) (lf 963877533110681628) (lf 8560117990604973473806) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 116557896908816) (lf 8781623064364780814404) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 918828887218683948) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 738675560972320788) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782210711) (lf 1008913530458210348) (lf 9002947938064399990804) (lf 118209782210711)) (node (lf 4362575917) (lf 112160655638556) (lf 8781695132953935151192) (lf 4362575917)) (node (lf 15101305045) (lf 918833285130879028) (lf 15101305045) (lf 15101305045)) (node (lf 141304157569248) (lf 972868789379727398) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 125906229502117) (lf 112163272900684) (lf 8707691955289546227748) (lf 125906229502117)) (node (lf 57729259987013) (lf 963857187447767070) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 138546787237952) (lf 15906709733) (lf 15906709733)) (node (lf 3178809) (lf 1062963871671484496) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 140754334449752) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1135023667417153620) (lf 8560226089090658467876) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 1134993975838097438) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 117653516173384) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3506557) (lf 7674737324360576057356) (lf 86321394720907)) (node (lf 3020234769) (lf 6715398548333900709904) (lf 7674737348549831868472) (lf 3020234769)) (node (lf 16309199059) (lf 112155421147176) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 936833944040112140) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 918821190502998046) (lf 9076734911060837531662) (lf 12013707411)) (node (lf 135802505322663) (lf 85766202261532) (lf 8707800060372300988486) (lf 135802505322663)) (node (lf 5973385289) (lf 819750793988456494) (lf 5973385289) (lf 5973385289)) (node (lf 135805928259798) (lf 1130504671606538262) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1946329101) (lf 98966985769012) (lf 7305658333195195957270) (lf 1946329101)) (node (lf 4228309023) (lf 86865713889310) (lf 1153052362329145452) (lf 4228309023)) (node (lf 6510338137) (lf 9298167918430513791028) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 1130531062167699512) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 1130538762238869612) (lf 4630683653)) (node (lf 11745452171) (lf 16912449603) (lf 1153049058962374692) (lf 11745452171)) (node (lf 130306960629957) (lf 810742494416699432) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 1080976068271784012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7526974222789667537028) (lf 107212047974416) (lf 8707908114877520871436) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 819734301314039824) (lf 9076770962947600744504) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 16107044904) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194641) (lf 698140415144149006) (lf 7584194641) (lf 7584194641))) (node (node (lf 12147990677) (lf 10603749406) (lf 7231862348601457147924) (lf 12147990677)) (node (lf 4362543157) (lf 94568469331996) (lf 8781713137456840015942) (lf 4362543157)) (node (lf 679963) (lf 1008901980485648430) (lf 679963) (lf 679963)) (node (lf 1693418338862825560) (lf 1107970730551590934) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 8191210140077751713934) (lf 112161125400640) (lf 8707754997987748134934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 94568603549726) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 12214403126) (lf 827459) (lf 827459)) (node (lf 3244321) (lf 1062957274601717828) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 8559928838321111941132) (lf 2617434119)) (node (lf 1062944631225090188) (lf 6420178585559972954128) (lf 8781532975879558823974) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 95662746484776) (lf 44535523156041) (lf 44535523156041)) (node (lf 59930564993069) (lf 8265105231896812109908) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 7305649321597894688782) (lf 87420906365063)) (node (lf 134702591025331) (lf 954842291477479440) (lf 9002902928456405270596) (lf 134702591025331)) (node (lf 48934106488855) (lf 94563235004460) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 1044920335231418382) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 810742501865848876) (lf 7674728321559367811092) (lf 14429642899)) (node (lf 1564851) (lf 963856087936139292) (lf 9003056057440805912656) (lf 1564851)) (node (lf 9224371956932425629850) (lf 8855401021365870575662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719037) (lf 1130534359360454692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 319523) (lf 1335360) (lf 7305658340891777351716) (lf 319523)) (node (lf 47833655336967) (lf 9297969747952281223198) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990851) (lf 138546787188800) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 1062958374113345606) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006739467) (lf 3309935) (lf 8707610877302113878028) (lf 1006739467)) (node (lf 1071961176664260774) (lf 79169132494864) (lf 9076843010646034153510) (lf 1071961176664260774)) (node (lf 62127843385361) (lf 12214255656) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091565) (lf 138553498501216) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435957263) (lf 1080971123422527516) (lf 7674728318260832927758) (lf 5435957263)) (node (lf 1499191) (lf 131951059927056) (lf 8707908145663846449220) (lf 1499191)) (node (lf 135804116066455) (lf 9298077842039919706156) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 1130504671472320532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14563860629) (lf 11544059948) (lf 8707908119275567382548) (lf 14563860629)) (node (lf 4094074909) (lf 8265096193911231774748) (lf 8781713147352444665944) (lf 4094074909)) (node (lf 14832804045) (lf 1008905279020466228) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 1062940781927301158) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682161262724) (lf 1080976073842098252) (lf 7305793448880598712356) (lf 1026919682161262724)) (node (lf 48933703852101) (lf 10603724830) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 1080980466318344256) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1098992666072973339) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1130534363923857512) (lf 1204359)) (node (lf 3825541159) (lf 1008923977362178134) (lf 9076734923155465437220) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 9298113863140357341214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 963886874261880904) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 116561319460899) (lf 9002902897670079692812) (lf 112710479093899)) (node (lf 7583670289) (lf 8264925050528321617936) (lf 9002902921859335503928) (lf 7583670289)) (node (lf 16309182611) (lf 1135019264605519912) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268718) (lf 1044920335097200652) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1220629) (lf 107212987547678) (lf 9076770939857856561166) (lf 1220629)) (node (lf 9076653869361651925142) (lf 963856087935942684) (lf 1153035867104346182) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 100067235512366) (lf 14564384981) (lf 14564384981)) (node (lf 135805122822326) (lf 1130512368188047382) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 846763051944411276) (lf 954862087988478004) (lf 7674674279463350894614) (lf 846763051944411276)) (node (lf 105015575691422) (lf 954849988058611742) (lf 1153056760509939822) (lf 105015575691422)) (node (lf 141302345490649) (lf 100060390490166) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 1130537659237564472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3490135) (lf 1130538762373087342) (lf 1351813)) (node (lf 3020251173) (lf 6346382602065745772560) (lf 7231952430489609371686) (lf 3020251173)) (node (lf 8707800064226900869260) (lf 918828887084204072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638249700) (lf 116561923440716) (lf 15638249700) (lf 15638249700))) (node (node (lf 7527046286980976582788) (lf 107212048023568) (lf 9076861010750892507148) (lf 7527046286980976582788)) (node (lf 16308953267) (lf 100065222246416) (lf 9076843020541638803512) (lf 16308953267)) (node (lf 134704738771141) (lf 7895990184446622285868) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107217) (lf 1130494775464869902) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295670933) (lf 95668450738216) (lf 8560027921910960783380) (lf 14295670933)) (node (lf 12416639157) (lf 95667980976156) (lf 1153052359779008582) (lf 12416639157)) (node (lf 1810635) (lf 112161863598126) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 1130504672546062372) (lf 1024123) (lf 1024123))) (node (node (lf 4362330129) (lf 13086867520) (lf 8560262110191096102934) (lf 4362330129)) (node (lf 97926681079912863791333380) (lf 7527055295275178770462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 12214452278) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 1130537660042870852) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3162467) (lf 6051207673089068548108) (lf 1237127)) (node (lf 1433647) (lf 7526983229984559317008) (lf 8707755006783841157158) (lf 1433647)) (node (lf 53331750412361) (lf 1080959575597105192) (lf 53331750412361) (lf 53331750412361)) (node (lf 59930162339885) (lf 8855446078252865290324) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 96217938911367) (lf 783715955829489692) (lf 8781388847497343172622) (lf 96217938911367)) (node (lf 101716973625493) (lf 1134986279256653840) (lf 8560226106682844512324) (lf 101716973625493)) (node (lf 65426780905495) (lf 1080958476085624876) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1071934784895041550) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 107213927022636) (lf 9076680871163843870740) (lf 12282159239)) (node (lf 1466539) (lf 10469507100) (lf 9003074071839315427408) (lf 1466539)) (node (lf 8389402717) (lf 123156980039726) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 828753601303609382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1466531) (lf 5235081251) (lf 8781397866791225835556) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 7822239229252087496734) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 963882476215304256) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 1130537660177088582) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476787339) (lf 3375481) (lf 8560117989505461846028) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1008885487810969616) (lf 9076897053841562697766) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 116553870213160) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104127393965) (lf 698139315498287116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435957261) (lf 89620801191966) (lf 8781532962685419290638) (lf 5435957261)) (node (lf 65424633159703) (lf 6420178592157042720796) (lf 1153049061109858372) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 8265096202707324796972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705544077493) (lf 1130512368053829652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1515669) (lf 95668450885678) (lf 1153051256911921172) (lf 1515669)) (node (lf 8389107741) (lf 8855401011470265925660) (lf 9076897081329353392216) (lf 8389107741)) (node (lf 14832738461) (lf 918833285130944564) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 1130537658029604902) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 123156241842254) (lf 8781532974780047196196) (lf 56628540203047)) (node (lf 99135754527527676485877828) (lf 1080950779504295966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 1080981565829988416) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 1107999867945271376) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 1044953871208480856) (lf 90117)) (node (lf 88859811120685952352403462) (lf 639043) (lf 8560181053094384680996) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 8855355976573503766558) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 1135039055815114816) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3187075) (lf 7674728317161321299980) (lf 24740957921293)) (node (lf 4362461225) (lf 774698305040252944) (lf 7969876246530466807864) (lf 4362461225)) (node (lf 131956429430988) (lf 524328) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298226494919463764140) (lf 1130494775330652172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026940557) (lf 783715955963707422) (lf 8707754993589701623822) (lf 14026940557)) (node (lf 101717107957927) (lf 7822131141761518780444) (lf 9076870048736472842308) (lf 101717107957927)) (node (lf 48934106603593) (lf 117659287601196) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041811574325428) (lf 1130531059751780372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 237595) (lf 954870335063883822) (lf 7305649325995941199894) (lf 237595)) (node (lf 16980091053) (lf 9298239962830412316700) (lf 1153051262549065832) (lf 16980091053)) (node (lf 6376054863) (lf 112162266251316) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 1130511270958104632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1071986464089030764) (lf 1335443)) (node (lf 57728185999397) (lf 1080987066810892384) (lf 9002983975657512042532) (lf 57728185999397)) (node (lf 100344827939109294114897932) (lf 8855446048566051340318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 14362001480) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 774698305241579536) (lf 8707800028486463782924) (lf 112710479126669)) (node (lf 11215908652483279650832) (lf 810727102596153360) (lf 8781587028970692018232) (lf 11215908652483279650832)) (node (lf 48933972254741) (lf 1080980466318344232) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 1098955282677194764) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537312403) (lf 1008895937332641822) (lf 1153049057485979662) (lf 10537312403)) (node (lf 35737953558581) (lf 6420241642551826022428) (lf 9076770970644182138950) (lf 35737953558581)) (node (lf 761939) (lf 1008901980485582894) (lf 761939) (lf 761939)) (node (lf 7986815065) (lf 1044920335768289302) (lf 7986815065) (lf 7986815065))) (node (node (lf 1302559) (lf 12080144436) (lf 7969876227838769135638) (lf 1302559)) (node (lf 581699) (lf 10603528222) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 1080963973643763766) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 1130512371275055172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 140754334679156) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 702640711941718032) (lf 9002839861568947552294) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 1080958476085461032) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726091) (lf 138552156323916) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 1008885487811190800) (lf 6051207674188580175886) (lf 43433863667727)) (node (lf 31339638464533) (lf 963849490866372624) (lf 1153055657374416952) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 7527082324569524437036) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 1130511268139532302) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836371463) (lf 13086818344) (lf 7231952420594004721684) (lf 47830836371463)) (node (lf 1007667) (lf 819740898383806492) (lf 8707836094666878156880) (lf 1007667)) (node (lf 2056415) (lf 1135002771931119662) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 936838892849070116) (lf 2072701) (lf 2072701))) (node (node (lf 6510092317) (lf 123156241842240) (lf 1153049058022850582) (lf 6510092317)) (node (lf 1026937276964839618) (lf 95668115193886) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925351) (lf 131953610063926) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 140754334285892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 7969732107153134878732) (lf 13355835527)) (node (lf 4228243471) (lf 8855148803294062952464) (lf 8560262118987189125158) (lf 4228243471)) (node (lf 53331750395977) (lf 954862082686615592) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639757) (lf 138552693194836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206245908614) (lf 89620667285532) (lf 1153012773601722382) (lf 783713206245908614)) (node (lf 134702322458773) (lf 9664315408) (lf 1153035866970128452) (lf 134702322458773)) (node (lf 119311441748167) (lf 963864884029227052) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566579) (lf 140747891392526) (lf 8389566579) (lf 8389566579))) (node (node (lf 118209782145171) (lf 954857684640227372) (lf 9002902902068126203924) (lf 118209782145171)) (node (lf 2056347) (lf 918820091125661724) (lf 1153055658985029712) (lf 2056347)) (node (lf 8389369933) (lf 8264961099116549947444) (lf 8389369933) (lf 8389369933)) (node (lf 17249042656) (lf 1130512369261789222) (lf 17249042656) (lf 17249042656))) (node (node (lf 88255274378863047984037892) (lf 1597512) (lf 7674674287159932289060) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 918821190502973470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 117653516173376) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 1130522267685158992) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 1130534362850115672) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1008922877850550356) (lf 9076689887159191650340) (lf 819750800901554310)) (node (lf 1679437) (lf 963857187447881758) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 954875276826345544) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 8781532961585907662860) (lf 80999653353768227677749252)) (node (lf 7583834159) (lf 8264916043329066860560) (lf 9002893914660080746552) (lf 7583834159)) (node (lf 1728595) (lf 123151745351720) (lf 1728595) (lf 1728595)) (node (lf 61030076637231) (lf 1130511268005314572) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3422740499) (lf 89620801388574) (lf 7969930266636251168782) (lf 3422740499)) (node (lf 135802102669479) (lf 774704900767809564) (lf 1153056757691367492) (lf 135802102669479)) (node (lf 5973401673) (lf 138550008840236) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 747682760361295894) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 1135002774548742190) (lf 9002749780780306956310) (lf 1269907)) (node (lf 4362592303) (lf 783713199668396062) (lf 1153055660595642472) (lf 4362592303)) (node (lf 15101321375) (lf 116560312827956) (lf 15101321375) (lf 15101321375)) (node (lf 3293453) (lf 1130517868027969592) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 1108015258624950299) (lf 2483134469)) (node (lf 11745468587) (lf 15033983072) (lf 8781695104366632828964) (lf 11745468587)) (node (lf 130306155323589) (lf 131951999451166) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161865) (lf 16107044936) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835717) (lf 89619861864464) (lf 8707836057283482812428) (lf 112711552835717)) (node (lf 11216124835160998084624) (lf 8855247882485865283600) (lf 8560262128882793775160) (lf 11216124835160998084624)) (node (lf 102762089264516544363790356) (lf 1080987063388209192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211025) (lf 1130538755796418572) (lf 7584211025) (lf 7584211025))) (node (node (lf 117108525670547) (lf 1134996726899245086) (lf 1153056754067488782) (lf 117108525670547)) (node (lf 4362543159) (lf 8264916049926136627228) (lf 9003056051943247773766) (lf 4362543159)) (node (lf 778315) (lf 918829986596061230) (lf 778315) (lf 778315)) (node (lf 7852597305) (lf 1071941933532561430) (lf 7852597305) (lf 7852597305))) (node (node (lf 999886538786652302) (lf 12215148598) (lf 7674737329858134196246) (lf 999886538786652302)) (node (lf 1630403) (lf 7895981169550786134046) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909264) (lf 963870381587365942) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440927) (lf 1130522266879852612) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 7305550241306580729868) (lf 1543626759)) (node (lf 130303739076749) (lf 85771570872336) (lf 7969876236634862157862) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 95661806960680) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 15033172046) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370723245044590043142) (lf 9664225296) (lf 6125057700878335901710) (lf 81605370723245044590043142)) (node (lf 93091568025198314593337380) (lf 9664200720) (lf 8560181070686570725444) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 819749694476828716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587536) (lf 1130517865209397262) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10256777044238822162438) (lf 1335336) (lf 8560117993903508357140) (lf 10256777044238822162438)) (node (lf 1548459) (lf 918820090991345692) (lf 1153040265822011472) (lf 1548459)) (node (lf 1728667) (lf 8855392014166615818286) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 1062939682415673380) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1297089473536049168) (lf 138549404860480) (lf 1153055655092715542) (lf 1297089473536049168)) (node (lf 8412670172895966150788) (lf 810734799580200990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 116553870278720) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 1130522267014070342) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1187975) (lf 3309933) (lf 7231871351402665394188) (lf 1187975)) (node (lf 131403384971431) (lf 783705503087001616) (lf 1153040263003439142) (lf 131403384971431)) (node (lf 53331750395921) (lf 100060793061416) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 138552827412566) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973581) (lf 1008895937198424092) (lf 9002839848374808018958) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 117657408552976) (lf 9002983993249698086980) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 7822338316140471222316) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 1130493676355878932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 1080958479508570156) (lf 9076734914359372414996) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 1008892084881047580) (lf 9003056061838852423768) (lf 4362575901)) (node (lf 15101305037) (lf 98961281515572) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 1130522264866586662) (lf 3162371) (lf 3162371))) (node (node (lf 810742502000967812) (lf 954875276826345539) (lf 8781478931584518651940) (lf 810742502000967812)) (node (lf 48933703852103) (lf 1008893184392560670) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 639040) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 1130533262801600592) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1062977065811017832) (lf 1335429)) (node (lf 2751782949) (lf 14228414548) (lf 8707800041680603316260) (lf 2751782949)) (node (lf 44535388872717) (lf 10603839518) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 123151745400904) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3539325) (lf 7969885229540465754124) (lf 95117487743115)) (node (lf 7583670313) (lf 783705504295010320) (lf 7969885253729721565240) (lf 7583670313)) (node (lf 14295916691) (lf 954875276826345512) (lf 14295916691) (lf 14295916691)) (node (lf 131957436268774) (lf 1130517865075179532) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161191059) (lf 918841536971112478) (lf 8560262105793049591822) (lf 14161191059)) (node (lf 135801968320663) (lf 85766739132444) (lf 8781587036667273412678) (lf 135801968320663)) (node (lf 6510288969) (lf 819750794927980590) (lf 6510288969) (lf 6510288969)) (node (lf 135805928259766) (lf 882790749182656534) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 4093878285) (lf 98960543318068) (lf 8560036930209727168534) (lf 4093878285)) (node (lf 12819292335) (lf 86866250760222) (lf 9076897092324469669996) (lf 12819292335)) (node (lf 6510288977) (lf 123157382692916) (lf 6510288977) (lf 6510288977)) (node (lf 3260687) (lf 1062950677531951160) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 140754334613612) (lf 4630814725)) (node (lf 15771984011) (lf 16913031292) (lf 9003074047650059616292) (lf 15771984011)) (node (lf 130305886822541) (lf 819749693805658152) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957033582820) (lf 13690847308) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046280383705464964) (lf 918813493921603600) (lf 9076842996352382992396) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 819734301850910736) (lf 8707908139066776682552) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 16912449576) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161873) (lf 1130485979371716622) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295474325) (lf 13087522846) (lf 7305649324896429572116) (lf 14295474325)) (node (lf 3825639465) (lf 783712101364776988) (lf 9076861042636729712710) (lf 3825639465)) (node (lf 104576584825608356753915930) (lf 11677532206) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862694456) (lf 140754333909014) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 2080612369) (lf 112155286855744) (lf 7969930271034297679894) (lf 2080612369)) (node (lf 46734412161093) (lf 6715398556030482104350) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 7822338321638029361206) (lf 827427) (lf 827427)) (node (lf 3277089) (lf 1130533261996294212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 8707502790911056789516) (lf 4764917767)) (node (lf 1062952877763674252) (lf 6715326490739862650896) (lf 9076680881059448520742) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 954858784151683112) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 8855401042256591503444) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387271) (lf 89620666974236) (lf 7674584203072756809742) (lf 96216999387271)) (node (lf 134702322573477) (lf 963849490866438160) (lf 9076689904751377694788) (lf 134702322573477)) (node (lf 65426915254295) (lf 954857684640202796) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 1130531059349127182) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546503) (lf 810742495423397932) (lf 7969876226739257507860) (lf 10671546503)) (node (lf 1564843) (lf 1008892084880932892) (lf 9076843033735778336848) (lf 1564843)) (node (lf 1810525) (lf 9298122879135705120814) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 1130537657895387172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351843) (lf 548928) (lf 7674593222366639472676) (lf 1351843)) (node (lf 98530627489893313900199942) (lf 98966650126366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 589888) (lf 1990819) (lf 1990819)) (node (lf 3309873) (lf 1130533262130511942) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597722763) (lf 3342703) (lf 1153012773467504652) (lf 9597722763)) (node (lf 1071952929991475342) (lf 79169669365776) (lf 1153049059096592422) (lf 1071952929991475342)) (node (lf 101553310987325458780586000) (lf 4832362536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057627309) (lf 138554572243056) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435957263) (lf 10940022812) (lf 7969876223440722624526) (lf 5435957263)) (node (lf 31339772698647) (lf 138548129792016) (lf 8781695121958818873412) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 112161729380396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461525) (lf 882790749048438804) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 11543273516) (lf 9076843000750429503508) (lf 1515671)) (node (lf 8389107765) (lf 8855392004271011168284) (lf 9076861052532334362712) (lf 8389107765)) (node (lf 16980353237) (lf 1080962874132135988) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 1130533259983028262) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 1135019264605519939) (lf 7674728330355460833316) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 86866653675550) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1135023662652096576) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 1098992668690514000) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1099005862830047336) (lf 1335431)) (node (lf 7046766631) (lf 14362632278) (lf 1153035864822644772) (lf 7046766631)) (node (lf 100344237589254090412032012) (lf 116558836432926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1008922871206674504) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 9076689873965052117004) (lf 86321394720901)) (node (lf 4362412049) (lf 8855220860888101011472) (lf 9076689898154307928120) (lf 4362412049)) (node (lf 8929188018558074372242) (lf 13690830888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131957436235950) (lf 1130531059214909452) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801122323) (lf 954852741804097566) (lf 8707908115977032499214) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 1008892084880736284) (lf 8560262136579375169606) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 95662343979054) (lf 15101272279) (lf 15101272279)) (node (lf 1112522164304265398) (lf 936833944711200790) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990878240020267148) (lf 954870335466537012) (lf 8560117995003019984918) (lf 990878240020267148)) (node (lf 532541) (lf 963857187447570462) (lf 1153056760912593012) (lf 532541)) (node (lf 141302345490641) (lf 918834384642506806) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162391) (lf 1130538758749208632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3539287) (lf 140754334629998) (lf 1613957)) (node (lf 3020201997) (lf 6641530507245635469328) (lf 7305739406784581795878) (lf 3020201997)) (node (lf 8707854109071898132620) (lf 94563234840616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16108036326) (lf 8855446073854818779212) (lf 16108036326) (lf 16108036326))) (node (node (lf 1171471) (lf 954842291477438480) (lf 1153051256375050252) (lf 1171471)) (node (lf 16308920467) (lf 79169669562384) (lf 1153049060304551992) (lf 16308920467)) (node (lf 119311307415701) (lf 8264925065921484406828) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 828747553117241358) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339626117) (lf 107214061027368) (lf 7231871355800711905300) (lf 99516339626117)) (node (lf 12416630964) (lf 810733699129049116) (lf 9076897071433748742214) (lf 12416630964)) (node (lf 2056413) (lf 954858784151945262) (lf 2056413) (lf 2056413)) (node (lf 1007731) (lf 882795697320525860) (lf 1007731) (lf 1007731))) (node (node (lf 6509813777) (lf 116559171977280) (lf 9076770944255903072278) (lf 6509813777)) (node (lf 97926681115941660810297348) (lf 783713201815928862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 116560447045686) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 1107993268392067099) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3195235) (lf 6789140486433576091660) (lf 1368199)) (node (lf 3154468903) (lf 711647911196475408) (lf 9076689888258703278118) (lf 3154468903)) (node (lf 62127843434569) (lf 11677319208) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 9298167936022699835476) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6420178585566483398790) (lf 89620667170844) (lf 9002749776382260445198) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 9664266256) (lf 8707800059272789360708) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1135001672419377196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1130534357884059662) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 918828892922937388) (lf 7674737328758622568468) (lf 14429642887)) (node (lf 1466523) (lf 963856087936204828) (lf 9076861048134287851600) (lf 1466523)) (node (lf 6510321693) (lf 131953073193006) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 1130504672680280102) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 10939383880) (lf 9002758795676143108132) (lf 1351717)) (node (lf 126458200121538) (lf 7896026205547059920926) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852597349) (lf 1008918473160097856) (lf 7852597349) (lf 7852597349)) (node (lf 3506485) (lf 1107994370387132486) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13624270987) (lf 3408249) (lf 8707691942095406694412) (lf 13624270987)) (node (lf 3154485289) (lf 9664004112) (lf 1153055656166457382) (lf 3154485289)) (node (lf 132506252353741) (lf 117653516058664) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167116) (lf 698140415009931276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 663569) (lf 107212987236382) (lf 9002893891570336563214) (lf 663569)) (node (lf 93696104730989123407855654) (lf 711654507326717980) (lf 8781713136357328388164) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 8855392013067104190508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980628) (lf 936833944576983060) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1777813) (lf 95668450951214) (lf 1153055654958497812) (lf 1777813)) (node (lf 12685058221) (lf 117658213859356) (lf 1153055659521900632) (lf 12685058221)) (node (lf 16980353181) (lf 98961281581108) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 1107976778201088038) (lf 3449251) (lf 3449251))) (node (node (lf 88858040197222780681601030) (lf 123151745400899) (lf 9002893903664964468772) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 10603790366) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 14362001472) (lf 15369543845) (lf 15369543845)) (node (lf 3260741) (lf 1107999865797787728) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 1130531064315183192) (lf 90119)) (node (lf 100617059360903) (lf 1597518) (lf 8707755005684329529380) (lf 100617059360903)) (node (lf 13758980235) (lf 9298077834343338311710) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 16107044928) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143965709) (lf 3219847) (lf 7969876222341210996748) (lf 42333143965709)) (node (lf 3154452497) (lf 774698305577123856) (lf 8560172056890246201400) (lf 3154452497)) (node (lf 123159329734800) (lf 112155286896680) (lf 123159329734800) (lf 123159329734800)) (node (lf 9298240007367613317292) (lf 828747552983023628) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114358941237388) (lf 810737553727979550) (lf 9002902898769591320590) (lf 114358941237388)) (node (lf 105015777091751) (lf 8264852999531353325596) (lf 1153052359644790852) (lf 105015777091751)) (node (lf 5973401685) (lf 8855446056262632734764) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 1062934734143586324) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 1008901984982138926) (lf 7674584207470803320854) (lf 253979)) (node (lf 16980091037) (lf 131951865233436) (lf 9076870068527682142312) (lf 16980091037)) (node (lf 6376054815) (lf 1008905279020580916) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 891813891691561016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 1130534364192292972) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1135030259721961539) (lf 9076770951952484466724) (lf 7046897705)) (node (lf 114912724082829) (lf 9298167906335885885470) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 1080987063388209224) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 878296495001272336) (lf 9002947933666353479692) (lf 112711552868493)) (node (lf 11216124825265393434640) (lf 810727102998806544) (lf 9002947957855609290808) (lf 11216124825265393434640)) (node (lf 64327403610133) (lf 1135023662652096552) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211053) (lf 1098963530625744908) (lf 7584211053) (lf 7584211053))) (node (node (lf 12147925139) (lf 1008893184392585246) (lf 9076861011850404134926) (lf 12147925139)) (node (lf 31339772813353) (lf 774704902110019612) (lf 1153040265150922822) (lf 31339772813353)) (node (lf 761931) (lf 1080959575597252654) (lf 761931) (lf 761931)) (node (lf 7986815033) (lf 1130531059885998102) (lf 7986815033) (lf 7986815033))) (node (node (lf 2080563215) (lf 13087703092) (lf 8560172038198548529174) (lf 2080563215)) (node (lf 614467) (lf 6420241643651337650206) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 1135007169977516086) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473693) (lf 936856485035114564) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 140754334695542) (lf 13221666949)) (node (lf 130303739125925) (lf 7822122127965194256400) (lf 9076626837863919976486) (lf 130303739125925)) (node (lf 61028331806735) (lf 1135001672419213352) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 14227767374) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 1134996725959720976) (lf 7305586271203111387150) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 1008885487811166224) (lf 1153056756886061112) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 7822230229749414133804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347153) (lf 891797947900542990) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47832447049751) (lf 112163272884264) (lf 7305739396888977145876) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 7822239228152575868956) (lf 8781623070961850581072) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 11677581358) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347548) (lf 1130522264732368932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092305) (lf 123151745310784) (lf 9076861016248450646038) (lf 6510092305)) (node (lf 954875284410613892) (lf 810734798640676894) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990887) (lf 138550679928886) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 936857584546742342) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 8560027917512914272268) (lf 11208417415)) (node (lf 7449468943) (lf 9297870661063897497616) (lf 8781623047872106397734) (lf 7449468943)) (node (lf 62127843418185) (lf 1008905279020367912) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639725) (lf 9298167937122211463254) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 107212853329948) (lf 7305739393590442262542) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 8265096187314162008080) (lf 8560262135479863541828) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1080958476085690412) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 140747018821646) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488007) (lf 963864889196724268) (lf 9076689878363098628116) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 7822338307344378200092) (lf 1153056758496673872) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 100067638165556) (lf 6241755165) (lf 6241755165)) (node (lf 141304157569248) (lf 936839992360697894) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 88255274414891845003001860) (lf 112161125417036) (lf 7969822192339821985828) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 86866653610014) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564549) (lf 123151745400896) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 1044949473161969744) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1130537661385048152) (lf 1106053)) (node (lf 1035923583015338118) (lf 1135023665269669972) (lf 1153030367264423972) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 1008893184392675358) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 1080976068271767624) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 9076680866765797359628) (lf 81000833945388945089052676)) (node (lf 7583686673) (lf 8855211853688846254096) (lf 9076680890955053170744) (lf 7583686673)) (node (lf 5839167571) (lf 131948912115752) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 891797947766325260) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 107212987432990) (lf 8560226076996030562318) (lf 5570224147)) (node (lf 135802102669463) (lf 783712100156768284) (lf 7969930297422576746566) (lf 135802102669463)) (node (lf 53332287332425) (lf 8264952088618760306734) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805995245751) (lf 1130494776001740822) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 1135014320159031342) (lf 9076536757075279380502) (lf 1269899)) (node (lf 4362592287) (lf 810734797835272222) (lf 1153056760107286632) (lf 4362592287)) (node (lf 14967038111) (lf 8265105214304626065460) (lf 14967038111) (lf 14967038111)) (node (lf 3162383) (lf 1130522266074546232) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 1108015261108060268) (lf 4630618117)) (node (lf 11611234443) (lf 16107044931) (lf 9003056033251550101540) (lf 11611234443)) (node (lf 114912724033677) (lf 138549069316126) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161833) (lf 16912449608) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552966797) (lf 107212047908880) (lf 9076770938758344933388) (lf 112711552966797)) (node (lf 1466419) (lf 9297969740255699828752) (lf 8707836081472738623544) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 15033172008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 140747891376140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283283) (lf 1134993975838007326) (lf 6051207677487115059220) (lf 117110136283283)) (node (lf 3825655849) (lf 8855211860285916020764) (lf 9076843028238220197958) (lf 3825655849)) (node (lf 680011) (lf 95662746697774) (lf 680011) (lf 680011)) (node (lf 7852466233) (lf 1130534358420930582) (lf 7852466233) (lf 7852466233))) (node (node (lf 999903581552459926) (lf 13087719478) (lf 7969885235038023893014) (lf 999903581552459926)) (node (lf 1663171) (lf 8264916051025648255006) (lf 1663171) (lf 1663171)) (node (lf 1153045214430691536) (lf 1008906378532159542) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3473695) (lf 1044942876092203076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 7674485122781442850828) (lf 2617368583)) (node (lf 846771849111306380) (lf 711647908646338576) (lf 8560172046994641551398) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 95662343831592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 16107044942) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 13087408144) (lf 6789140487533087719438) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 918813493921644560) (lf 8707755023276515573828) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 100067101294636) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804368) (lf 972862741193359374) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10671546515) (lf 783720904101576748) (lf 1153022669609173012) (lf 10671546515)) (node (lf 1548443) (lf 85767141982236) (lf 8707908152260916215888) (lf 1548443)) (node (lf 2056395) (lf 116559910174766) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 1130533259848810532) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297089473536032784) (lf 138546787147840) (lf 6789149506826970382372) (lf 1297089473536032784)) (node (lf 1630279) (lf 7822230222052832739358) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 117653516124224) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 1044943975603830854) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3244399) (lf 7305658327697637818380) (lf 1187973)) (node (lf 131403384938639) (lf 810727101253877776) (lf 8707908129171172032550) (lf 131403384938639)) (node (lf 62128917192777) (lf 963870381587218472) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823917) (lf 9298240000213807661152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898509) (lf 1008913529384468508) (lf 1153022669206519822) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 9298167898639304491024) (lf 9076770969544670511172) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 8265060173910305767468) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576213) (lf 747682760227078164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237141) (lf 1080971124496269356) (lf 8560262109091584475156) (lf 1237141)) (node (lf 8389140541) (lf 1080949679992717340) (lf 9076843038133824847960) (lf 8389140541)) (node (lf 16980386013) (lf 954862082686713908) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 1044926383417786406) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631049378) (lf 954875284275494988) (lf 9002839860469435924516) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 1080950779504230430) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 963886874261880896) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 1071971070926241872) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1130533264412213352) (lf 1597573)) (node (lf 31338833174565) (lf 14227767363) (lf 8781587017975575740452) (lf 31338833174565)) (node (lf 59928820162573) (lf 7896161313535881281566) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 131948912164936) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 3383707) (lf 8560181039900245147660) (lf 112709673787531)) (node (lf 4362444817) (lf 783705504831881232) (lf 8560181064089500958776) (lf 4362444817)) (node (lf 16309215443) (lf 1008918473160097832) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 972862741059141644) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 89620801503262) (lf 8781623034677966864398) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 918820090991149084) (lf 9002947965552190685254) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 7896026214343152943150) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 135805928128694) (lf 1130511268676403222) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6241361933) (lf 918833285130903604) (lf 7231952421693516349462) (lf 6241361933)) (node (lf 12819292319) (lf 918821190502776862) (lf 1153055660864077932) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 131953475846196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 1130533261190987832) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3408215) (lf 1130537662861443182) (lf 1155205)) (node (lf 8633859947400709554314) (lf 5829873768000938803216) (lf 9076861023945032040484) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 94562295316520) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582820) (lf 8855392030659290234956) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980976582794) (lf 918841536031588368) (lf 1153049057351761932) (lf 7527046286980976582794)) (node (lf 16308936883) (lf 819734302253563920) (lf 8781695115361749106744) (lf 16308936883)) (node (lf 119311307530437) (lf 783720897457799212) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107241) (lf 738675560569667598) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925125) (lf 94568939094056) (lf 7674584206371291693076) (lf 12147925125)) (node (lf 4362543145) (lf 8264925057125391384604) (lf 1153051260267364422) (lf 4362543145)) (node (lf 1827037) (lf 7896125293534955274286) (lf 1827037) (lf 1827037)) (node (lf 1693418338057388088) (lf 747687708499165220) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 4362330141) (lf 112163272884288) (lf 8560226081394077073430) (lf 4362330141)) (node (lf 55531042086981) (lf 783713200876404766) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 112162400469046) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 1071964473856475204) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 9002650696090946486284) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 711647910256951312) (lf 7969885243834116915238) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 963865983540641832) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 9298122900026426048596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938927759) (lf 107212853018652) (lf 7969732108252646506510) (lf 96217938927759)) (node (lf 134702322573461) (lf 1008885487811231760) (lf 1153030369411907652) (lf 134702322573461)) (node (lf 47834326425623) (lf 963864884029161516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 1062934733740933134) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282224791) (lf 94568939257900) (lf 8560172037099036901396) (lf 12282224791)) (node (lf 1564827) (lf 1080949679992602652) (lf 1153049061915164752) (lf 1564827)) (node (lf 6510321749) (lf 117659421818926) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 1130538757407031332) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368227) (lf 1597504) (lf 7969741127546529169444) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 819741997895434270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 112155421147200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 1071965573368102982) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 7305739392490930634764) (lf 11476770955)) (node (lf 1071961176664260750) (lf 79170072018960) (lf 9076861025044543668262) (lf 1071961176664260750)) (node (lf 101553901283135817486237712) (lf 112155286831144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104127590605) (lf 698136016963354636) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 139277) (lf 10469531676) (lf 8560172033800502018062) (lf 139277)) (node (lf 65424767508519) (lf 711654505716105244) (lf 9003056050843736145988) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 11543363628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461493) (lf 1130511268542185492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1777815) (lf 810743601377476654) (lf 1153049057888632852) (lf 1777815)) (node (lf 4094009373) (lf 116558702215196) (lf 1153051261475323992) (lf 4094009373)) (node (lf 14832803997) (lf 1135006070465888308) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 1071947981182058534) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 13690830915) (lf 7969876235535350530084) (lf 1368103)) (node (lf 57730333745221) (lf 954849988058873886) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 14227767360) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 1098992666543030352) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1130537662458789992) (lf 1597575)) (node (lf 57728185999399) (lf 14362001475) (lf 8560262117887677497380) (lf 57728185999399)) (node (lf 100344827885064449117683724) (lf 8265105202209998159902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 14227767368) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 878287698908119056) (lf 1153030365653811212) (lf 95117487743109)) (node (lf 7583834153) (lf 9297942718657935556624) (lf 1153030368606601272) (lf 7583834153)) (node (lf 1744981) (lf 123151745400872) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 1062934733606715404) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 954849988058832926) (lf 8781695092272004923406) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1080949679992406044) (lf 8707836089169320017990) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 918829986595995694) (lf 15101272277) (lf 15101272277)) (node (lf 7986913385) (lf 1130517865746268182) (lf 7986913385) (lf 7986913385))) (node (node (lf 990895282651873428) (lf 1008905279020490804) (lf 9002839852772854530070) (lf 990895282651873428)) (node (lf 532537) (lf 1008893184392364062) (lf 532537) (lf 532537)) (node (lf 123709890961617) (lf 100060793143350) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 140754334187576) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 1108019656671526939) (lf 10000375941)) (node (lf 7315234853) (lf 702640711002193936) (lf 7969822193439333613606) (lf 7315234853)) (node (lf 8707854107422429315212) (lf 954857684640038952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16108036324) (lf 9298167931624653324364) (lf 16108036324) (lf 16108036324))) (node (node (lf 25840603766799) (lf 963849490866135056) (lf 1153055654421626892) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 918813493921579024) (lf 9076861034940148318264) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 8855220876281263800364) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 1130504671069667342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525670533) (lf 10939269160) (lf 7305658332095684329492) (lf 117108525670533)) (node (lf 499739) (lf 810733699665920028) (lf 1153055658313941062) (lf 499739)) (node (lf 1810587) (lf 963865983540903982) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1130511269615927332) (lf 2072827) (lf 2072827))) (node (node (lf 6510092319) (lf 116553870237760) (lf 8707908120375079010326) (lf 6510092319)) (node (lf 97926681115943859833552900) (lf 7822203200455068467230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 8265105215404137693238) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1107993268728021060) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1630343) (lf 3309923) (lf 7231862344203410636812) (lf 1630343)) (node (lf 3154468879) (lf 7822131135164449013776) (lf 7969930279830390702118) (lf 3154468879)) (node (lf 44535523123217) (lf 819754091852234792) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016382146554406048989228) (lf 123159530176596) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 711647915559436422) (lf 85766403784732) (lf 9076536752677232869390) (lf 711647915559436422)) (node (lf 134702591025301) (lf 112159850332176) (lf 8781587035567761784900) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 11543248940) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 1130537656418992142) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 918841537910636588) (lf 7969885233938512265236) (lf 14429905047)) (node (lf 2056371) (lf 1008892084880998428) (lf 1153051260938453072) (lf 2056371)) (node (lf 6241820749) (lf 138550143057966) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686305) (lf 882796796832153638) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 29140078370853) (lf 5235081283) (lf 1153012775078117412) (lf 29140078370853)) (node (lf 117661100425350) (lf 8264961087021922041886) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047258181) (lf 1135019264605519936) (lf 7047258181) (lf 7047258181)) (node (lf 3522869) (lf 1130538759688732742) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13624500363) (lf 3424633) (lf 9076626823570268815372) (lf 13624500363)) (node (lf 4362461229) (lf 6420241635954756255760) (lf 1153056755678101542) (lf 4362461229)) (node (lf 123709085556881) (lf 123151745286184) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368016167084) (lf 738675560435449868) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956877) (lf 774708756708950046) (lf 7674737325460087685134) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 711654507863588892) (lf 9003074065242245660740) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 9298113870836938735660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 1130517865612050452) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14564139157) (lf 918841538044854318) (lf 6125057705276382412822) (lf 14564139157)) (node (lf 12685058205) (lf 8855446047466539712540) (lf 1153056759033544792) (lf 12685058205)) (node (lf 6510338135) (lf 1008905279020531764) (lf 6510338135) (lf 6510338135)) (node (lf 3482023) (lf 1130538757541249062) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120685952419553314) (lf 131954482479182) (lf 9076680879959936892964) (lf 88859811120685952419553314)) (node (lf 5302231115) (lf 918821190637289502) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1080987063388209216) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1130538760359821392) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 1062968269717995608) (lf 155659)) (node (lf 127005875364007) (lf 963886881576763476) (lf 8781541981979301953572) (lf 127005875364007)) (node (lf 15772246155) (lf 112160789856286) (lf 15772246155) (lf 15772246155)) (node (lf 7986864231) (lf 16912449600) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217707533) (lf 3375485) (lf 8560172032700990390284) (lf 42334217707533)) (node (lf 7583686697) (lf 774698305979777040) (lf 8707746009480191049784) (lf 7583686697)) (node (lf 131955422757008) (lf 5235081256) (lf 131955422757008) (lf 131955422757008)) (node (lf 1957999) (lf 1130504670935449612) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 810734798842003486) (lf 9076689875064563744782) (lf 1204243)) (node (lf 135802505339063) (lf 8855148809891132719132) (lf 9076897070334237114436) (lf 135802505339063)) (node (lf 53332287348809) (lf 9298167914032467279916) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986896983) (lf 1130537656821645332) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286299) (lf 1008901980485607470) (lf 7969732112650693017622) (lf 1286299)) (node (lf 1135011022027194524) (lf 138548935098396) (lf 1153052362060709992) (lf 1135011022027194524)) (node (lf 6375989279) (lf 12080234548) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 1130512370469748792) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1099008061853302892) (lf 1089541)) (node (lf 10920940896786378440740) (lf 15033720928) (lf 1153040262869221412) (lf 10920940896786378440740)) (node (lf 130305886871749) (lf 123155906297886) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 1135030259721961544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 783715955024183312) (lf 9076734909961325903884) (lf 95118293049477)) (node (lf 11216124835161132335120) (lf 7822230214356251344912) (lf 9076734934150581715000) (lf 11216124835161132335120)) (node (lf 64327135043605) (lf 1080981565829988392) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 1130537656284774412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 1008913529518686238) (lf 1153051256509267982) (lf 14295408787)) (node (lf 3825655861) (lf 774704902646890524) (lf 8707908146763358076998) (lf 3825655861)) (node (lf 761883) (lf 1135002771931004974) (lf 761883) (lf 761883)) (node (lf 7986683961) (lf 1062934734277804054) (lf 7986683961) (lf 7986683961))) (node (node (lf 86441664369572064459407374) (lf 100066497396790) (lf 8707745990788493377558) (lf 86441664369572064459407374)) (node (lf 680003) (lf 6641602572536254922782) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 12214337590) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 1130517868833275972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 6051171644292049518604) (lf 13221798021)) (node (lf 103915460010125) (lf 8264843985735028801552) (lf 1153022670817132582) (lf 103915460010125)) (node (lf 61028197523471) (lf 11543085096) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 14362001486) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370651179753903570950) (lf 1134986279256612880) (lf 7674521152677973508110) (lf 81605370651179753903570950)) (node (lf 64325255864341) (lf 1080943082922835984) (lf 7674737355146901635140) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 9297969755648862617644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314385) (lf 1130512367651176462) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256632915856606773254) (lf 13086867496) (lf 7674674278363839266836) (lf 10256632915856606773254)) (node (lf 1564861) (lf 100066027552796) (lf 9002983999846767853648) (lf 1564861)) (node (lf 1728715) (lf 7896161322331974303790) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 1044925283906158628) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297071879068286992) (lf 123158389325888) (lf 1153051257046138902) (lf 1297071879068286992)) (node (lf 1026932878448541828) (lf 810734799177547806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 112155286896704) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 1130517868967493702) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 8707601870102859120652) (lf 13355901063)) (node (lf 61026049777679) (lf 86871082516496) (lf 9002983976757023670310) (lf 61026049777679)) (node (lf 44535388905489) (lf 1135006070465789992) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 123159664394326) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 954870333855924252) (lf 7969822180245194080270) (lf 1187857)) (node (lf 9002857885867424759972) (lf 9298113855443775946768) (lf 8707836088069808390212) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 11543314476) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 140754333843470) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532423) (lf 1008900880973979692) (lf 8560226080294565445652) (lf 118208171532423)) (node (lf 4362575925) (lf 8265060165114212745244) (lf 8707908156658962727000) (lf 4362575925)) (node (lf 8389369885) (lf 98960878862388) (lf 8389369885) (lf 8389369885)) (node (lf 17248944352) (lf 1130517866820010022) (lf 17248944352) (lf 17248944352))) (node (node (lf 99517413499013) (lf 112155421147203) (lf 8560118002699601379364) (lf 99517413499013)) (node (lf 48933166964805) (lf 954849988058808350) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 131948912164928) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 1130531063778312272) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1130538760896692312) (lf 1138821)) (node (lf 1035927981061849222) (lf 1135023662652096579) (lf 7969930278730879074340) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 1080950779504345118) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 13690830920) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 1153029266142167052) (lf 81000834017446539126980612)) (node (lf 4362444841) (lf 94567664025616) (lf 1153029269094957112) (lf 4362444841)) (node (lf 14430150867) (lf 589864) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 1130512367516958732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 918823944785068062) (lf 9002947934765865107470) (lf 10134659219)) (node (lf 135801968418983) (lf 819740897712603164) (lf 8560226107782356140102) (lf 135801968418983)) (node (lf 6510288981) (lf 98967723868206) (lf 6510288981) (lf 6510288981)) (node (lf 135805189939383) (lf 828747553654112278) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1286173) (lf 11677491246) (lf 6789149499130388987926) (lf 1286173)) (node (lf 4228309039) (lf 819741997224230942) (lf 9076870070726705397868) (lf 4228309039)) (node (lf 1843297) (lf 117659824472116) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 1044936279022436408) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 1108015258960576620) (lf 2483200005)) (node (lf 15772000427) (lf 16912769148) (lf 9076843009546522525732) (lf 15772000427)) (node (lf 130306155323533) (lf 783720896249823272) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047028777) (lf 1008918473160114252) (lf 7047028777) (lf 7047028777))) (node (node (lf 6346382602072256233604) (lf 89619861930000) (lf 1153040261258608652) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 98965710602256) (lf 9002983986652628320312) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 1135039055815114792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194665) (lf 140754333827084) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537312389) (lf 10940039198) (lf 6789140490831622602772) (lf 10537312389)) (node (lf 35737953542185) (lf 9297933718055750565916) (lf 1153049061244076102) (lf 35737953542185)) (node (lf 1007699) (lf 963865983540854830) (lf 1007699) (lf 1007699)) (node (lf 7047159865) (lf 1130537656955863062) (lf 7047159865) (lf 7047159865))) (node (node (lf 999903581552459918) (lf 10939334720) (lf 8560181045397803286550) (lf 999903581552459918)) (node (lf 1728707) (lf 8855211861385427648542) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1080963973643829302) (lf 843877) (lf 843877)) (node (lf 3178785) (lf 1130531062973005892) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 7969633027961332547596) (lf 4764852231)) (node (lf 1062952877763674276) (lf 6346391609265000529936) (lf 8707745999584586399782) (lf 1062952877763674276)) (node (lf 1712209) (lf 918829986595848232) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 16912449614) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96216999387275) (lf 734173611149213724) (lf 7231862345302922264590) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 79170072281104) (lf 8781541999571487998020) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 918828887084367916) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011597586640) (lf 1130522263255973902) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12282159251) (lf 878297596391964716) (lf 7305793440084505690132) (lf 12282159251)) (node (lf 2056381) (lf 954848888547180572) (lf 8781695128555888640080) (lf 2056381)) (node (lf 1663131) (lf 8265105211006091182126) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 1071946881670430756) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 524323) (lf 7231871364596804927524) (lf 303139)) (node (lf 47834058006599) (lf 8264952079822667284510) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 123151745351744) (lf 1925283) (lf 1925283)) (node (lf 3178801) (lf 1130531063107223622) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9664774276) (lf 3285391) (lf 8560036924712169029644) (lf 9664774276)) (node (lf 855780147877691534) (lf 819734300642836496) (lf 9003056034351061729318) (lf 855780147877691534)) (node (lf 53331750363153) (lf 1008906378532012072) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091597) (lf 131956428636256) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 139279) (lf 1080953531236483100) (lf 7305793436785970806798) (lf 139279)) (node (lf 9002857885867424645268) (lf 123154966773776) (lf 1153040265016705092) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 8855355984270085161004) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 1130494775867523092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416376981) (lf 1135014320024813612) (lf 9076770943156391444500) (lf 12416376981)) (node (lf 4094074925) (lf 10469621788) (lf 1153049062452035672) (lf 4094074925)) (node (lf 15101304989) (lf 963869282075672628) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 1130531060959739942) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 1008918473160097859) (lf 1153022670682914852) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 1134993975837982750) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1008922871206674496) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 1130534362313244752) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1071984265065775208) (lf 1138823)) (node (lf 57727112241189) (lf 14228676692) (lf 9002947946860493013028) (lf 57727112241189)) (node (lf 59928551661581) (lf 8265096195010743402526) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 639048) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 107212852977692) (lf 8707754992490189996044) (lf 95118293049483)) (node (lf 7583834157) (lf 783705505234534416) (lf 8707755016679445807160) (lf 7583834157)) (node (lf 14430134419) (lf 1080976068271767592) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 1130522263121756172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 86866653634590) (lf 9002983963562884136974) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 954848888546983964) (lf 9076734941847163109446) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 8264961095818015064110) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 891797948437413910) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663780156267462668) (lf 98966985883700) (lf 7305739397988488773654) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 86866653413406) (lf 1153056760375722092) (lf 12819226783)) (node (lf 123710025179345) (lf 138550545711156) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195157) (lf 1130534360702631992) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3473751) (lf 1108016360619688046) (lf 1220741)) (node (lf 1417261) (lf 702640709391581200) (lf 1153055656032239652) (lf 1417261)) (node (lf 8117504253868195217548) (lf 94562832187432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957033582820) (lf 9298113888429124780108) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980775231620) (lf 79170072240144) (lf 9003074034455920082956) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 8264961079325340647440) (lf 9003056044246666379320) (lf 12282388627)) (node (lf 134704470319301) (lf 783720898397323308) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363565) (lf 747682759824424974) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408773) (lf 107213926793256) (lf 7969732111551181389844) (lf 14295408773)) (node (lf 11511056563710617616424) (lf 8855220867485170778140) (lf 9076870049835984470086) (lf 11511056563710617616424)) (node (lf 1810643) (lf 8265060175009817395246) (lf 1810643) (lf 1810643)) (node (lf 1693417238545760312) (lf 1130494776941264932) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6509813789) (lf 10939383872) (lf 9076734915458884042774) (lf 6509813789)) (node (lf 46734412128261) (lf 783713201413275678) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 1008906378532208694) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 1130534361507938372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1152999579327774732) (lf 1171591)) (node (lf 1062952877763625100) (lf 711647910793822224) (lf 8560181054193896308774) (lf 1062952877763625100)) (node (lf 44535523155985) (lf 1008901980485435432) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722466349) (lf 117661971955796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911371) (lf 878296495806578716) (lf 8560027918612425900046) (lf 96217938911371)) (node (lf 134702859493557) (lf 1080943082922901520) (lf 7969930296323065118788) (lf 134702859493557)) (node (lf 52232641372183) (lf 1008900880973955116) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662515) (lf 1071941932995690510) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429708439) (lf 94562496806956) (lf 9002893894868871446548) (lf 14429708439)) (node (lf 2056383) (lf 1134992876326354972) (lf 8781713142954398154832) (lf 2056383)) (node (lf 6510321741) (lf 9298167915131978907694) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 140754334023716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 112163272884296) (lf 8560036937906308562980) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 819741998834958366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 954875276826345536) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 1130534361642156102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624254603) (lf 3252619) (lf 7969822179145682452492) (lf 13624254603)) (node (lf 1071961176664227982) (lf 954842291477217296) (lf 1153052357631524902) (lf 1071961176664227982)) (node (lf 101553901350691461298454544) (lf 5235015720) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104127590573) (lf 1130481581190922252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957261) (lf 13087506460) (lf 8707745986390446866446) (lf 5435957261)) (node (lf 65424767508503) (lf 6346391615862070296604) (lf 9076843027138708570180) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 7896161321232462676012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664330421) (lf 891797948303196180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139159) (lf 819750800632234030) (lf 9076861015148939018260) (lf 14564139159)) (node (lf 8389107757) (lf 8265105201110486532124) (lf 9076870059731589120088) (lf 8389107757)) (node (lf 16980353229) (lf 12080119860) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1130534359494672422) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 13691805772) (lf 8560172045895129923620) (lf 30239724216359)) (node (lf 57730333810761) (lf 963857187447832606) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 1008923970718318656) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 1130537660848177232) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1130538761970434152) (lf 1204363)) (node (lf 3825541157) (lf 14362894422) (lf 8707836070477622345764) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 8855401012569777553438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 1008923970718318664) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 734173610343907344) (lf 7969930265536739541004) (lf 112709673787525)) (node (lf 7583637521) (lf 95667175669776) (lf 7969930289725995352120) (lf 7583637521)) (node (lf 64327135158293) (lf 131948912164904) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 1130533258238197772) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 963857187447791646) (lf 9003056021156922195982) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1134992876326158364) (lf 8781623065464292442182) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 95662746632238) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986913369) (lf 972862741730230294) (lf 7986913369) (lf 7986913369))) (node (node (lf 990895282651873420) (lf 1135006073083625524) (lf 7305793441184017317910) (lf 990895282651873420)) (node (lf 1597507) (lf 1080950779504033822) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 954863182198341686) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277079) (lf 891820488761327684) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 1130538762775740532) (lf 11074117765)) (node (lf 7315234829) (lf 702640711539064848) (lf 8560118003799113007142) (lf 7315234829)) (node (lf 8707854109071898083468) (lf 963864884028997672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 123158993305676) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789811215) (lf 963849490866397200) (lf 1153056753933271052) (lf 43432789811215)) (node (lf 1482805) (lf 79170072215568) (lf 1153051259327840312) (lf 1482805)) (node (lf 134704470204565) (lf 95669054717996) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 882790748645785614) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7822230220957683957892) (lf 13086752808) (lf 7969741118750436147220) (lf 7822230220957683957892)) (node (lf 516147) (lf 8264952078723155656732) (lf 1153056757825585222) (lf 516147)) (node (lf 1827027) (lf 1008901980485697582) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 891802896575283236) (lf 2056435) (lf 2056435))) (node (node (lf 4362313745) (lf 116561319460928) (lf 8781695096670051434518) (lf 4362313745)) (node (lf 125908377247941) (lf 8264925058224903012382) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 117659958689846) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 1130538759554515012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 7305649320498383061004) (lf 10134610055)) (node (lf 3154436111) (lf 7895918111459421437968) (lf 8560226090190170095654) (lf 3154436111)) (node (lf 62128917192783) (lf 98960341893160) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091627) (lf 9298239993616737894484) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783705509597364358) (lf 107212853215260) (lf 7305658328797149446158) (lf 783705509597364358)) (node (lf 134702859460773) (lf 1008885487811280912) (lf 9002947964452679057476) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 918828887084433452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 1107970730014720014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 94568939372588) (lf 8560181044298291658772) (lf 100615985488019)) (node (lf 1400987) (lf 1080949679992668188) (lf 1153052360450097232) (lf 1400987)) (node (lf 8389369941) (lf 7527091336166825705524) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569248) (lf 1130511269750145062) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 88253503491431971867082756) (lf 13086867528) (lf 7231952429390097743908) (lf 88253503491431971867082756)) (node (lf 126457193447558) (lf 100066161770526) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047258149) (lf 13690830912) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 140754334302278) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1153022669072302092) (lf 7453250302387237781643)) (node (lf 3154485265) (lf 6641602564839673528336) (lf 7305793459875714990136) (lf 3154485265)) (node (lf 132505178579089) (lf 131948912050216) (lf 132505178579089) (lf 132505178579089)) (node (lf 8855504637150434525356) (lf 1130493675819008012) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697059469) (lf 774706001822973982) (lf 7969885230639977381902) (lf 114908697059469)) (node (lf 93696104703966975552176150) (lf 7526983236581629083676) (lf 9076861041537218084932) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 116559775957036) (lf 1777753) (lf 1777753)) (node (lf 1135041812513849524) (lf 1130522263658627092) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1777849) (lf 95668451000366) (lf 6789140491931134230550) (lf 1777849)) (node (lf 16980091061) (lf 9298167905236374257692) (lf 8781713156148537688168) (lf 16980091061)) (node (lf 6510338127) (lf 12080185396) (lf 6510338127) (lf 6510338127)) (node (lf 3514795) (lf 140754334040102) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 138546787237955) (lf 7674737337554715590692) (lf 88859811084653856798556166)) (node (lf 7181279307) (lf 7822338308443889827870) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 1135030259721961536) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 140751448268880) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p36991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53762db86bb29b953a60e886110401539e30c9434a9b353641eb54e5862613b438a54e3875217b41e454e1a42a1aec90d54df84b20392a6ec63f2429536e1d1860d099e0f5aa6cc4cd0e29535e006801d0bee12e41e454d58fee200aa69c1d105e608740a394ab0401534642587c6a99f05fc0bc920f226a13440848148a99b150421a54cb8b961a72a64c26103fd51562e586fa89f70eaca2a44f989f214fc27d54c780d2501aa62c5192987123c27b54c18da617dc2ea54bf89460eeaa5ec5f70972515a42cc3a910b105261d183d7029252eea54880687c3183426c83d6863b188402e83e086370c6c1a8831ca97300d407e9488a96f012c0d28148a96b17ac31c543f839e50faa59c1d104be07fc06294b18f8652be43b879087b70eac1ed54ad83a204241798201029652ae3e294a990de1e7a177c06307bd0bae177834905d5529e2b485890b4920ce0348832a94b055c2c684f6a94704cc2ba84c4a94313a41ed4cc78bda18ca381c7031aea0ddc660470386da0d9c1b48cc68dff074c01f81ea8d0b1c0c2de86fe8d031a142dd8680a93f1d742d447cd90ea1f32a4ec6e70dd237caa4dc7610b5552662fd81f2a92f1b4c37e54958da617dc37e41af869a0d1c2c581aea92715b43b04211872a0e5c108549187260c52a47c5d30049447e88b90e721d21ca48755117a23e1cbc3959116a23f444c396911ea91b52349a893410e5a4a820f1c1cf005609040f1548da91a4d1c395929ea91b1cbc39492a4a09b03ec07780f52099522e03980dea91301cc05947198e7a1d8a38ac7150b8a1c62a28c34528a2221a2d6c3a90ad215ac1e545ab8b5a14d42d547e390fe1f8aa43c7130e220c4c27a5485861a13d20cfc187033d520e2c585a4a90301cc058547f831a061c058449189221b7aa3ec07301b951ee0eb822d004951e638e8ff2a8ef184c349547585ea0802a39c01b0ba951c630883d587460f52958d4710e561ca49585471a5821cbc9bc546f874601541eb546d85620d92573c7210e3e4aaa556c1d50c3e1752272c11509ca126a553cae7155a1b945534ae78dce1ba457344b5896a515a3e8c8770fa151ae31881ff28d31a6442f47cf91061f3aa33c8011041519638e8ffca8c7110c56754619f320b0c783545f823a1b94783545d8dca318aa2dc4a928b32234415c87f1055515e1d4945580760f22a29c5d50e7e1b642a85451912a1faaa27c62f18fd21f644687330ef71dec43e544d8e164c5aa25c3a1077120064418800a89314f42a78436a88f073c0f147478e721d1aa22c1a51499510e13786968e8b1ce43a246d58e7e1b52a20c3a10bba0fcc1dc46d58daa1542a1fc2c30bbe00bc0f253ad8dee1d5a05cc3fd0aae106a05ac0b5001e02e2376c3952759149637986ed0ba9108e1bb865b0e9506b60c481ac883b10742928422a87b155428685948eb315dc3ac543b8e7a1d5c3ac86d30be21752a1cc1d3007217e416d81f08ee301141e2476f80161dc43b7442580ee109405943e380ce0eac278862107c550de2f683c2a86b0754184820ea867177c0f1543185720d92a17c571087550b61d5861707c150aea1592630e4e49c2a15c72f0e4a49a2a14c2b1062d4d269a4929f25421c8c9535349a6924d043939352a6931cbc3929348a84f0eac1ee54258752074c0238024a847123c2a854218be610c41e5541f84560932a0ec8850f2d3b5e76d8ed70aa1506e2fd8047078d506642587fc8f6f22143db44eb8da61c5a1eec4eb07b9505e30b94108f7b13a438b47798ef21ef2a0ac02500ff063403f483f90de20faa09c3ab07b950461d583dea81f189413854078756501aa06c34b04e9502e00f816a8f5b112c3be87aca813190434954078c4a0f7aa02c623041d1e9e2b787a6a8070e040ce5401827a04ac0124137824e04dc01253ff845609d20cec57503394ff62b884c2a7f70eac1f153f9875618941f153f783aa189410853f58ff21e1e43b8786903b225440e53f38ff61e66437879890d321dc43453f18da61bea3eec56b086d1e063c087dca7df15b41bf93ed8e7a1d623fbc8850fed20ce312820e903f2254419477d8efa207a9f5c889109d4fa64198895110d20e641c88570fc94f860c393e0a7cf1ff442587ba907b1fdc442883c815b15e405653e18af64f829f2c7f7110a21829f1c189031a03729f0c385033d4f7e37383730e914f761158270a7b71854319463d8b721c4a31dc63b0b7218f29ecc5c50b961a4a9ebc5b90b761a4a9eac77f11214f4e30d8712a7a3184c31d53cf8c5a323a9e2c37127894f360eb81d906c94f2e115825295af0a7414d8ad6a7931cf41c186790eb54ebe39c93aea78f015c037800f01b94f1639c85670dce1d229e1c38927611e8644587a0a78303640d747d791161f5a9dfc3ad075e15429dec505091a12b29ddc2b1277308ac1bd8364a76f0df4098939ca76b2a540dc8bb6a7670dec12953b1855e0bf29d7c5670e914eb60c4815503594eae2f5863290b317dc1e4469b8f6a1a6644187be81c71a642e1869a81c3038400b80e28edb1db442c85b6821f043c01253a9831206ba9d3c48f098922264458888a74b015c06e53a386f6093a9d0c5b710be220c42c40ad830e02b43d3c381033d1dfe3bf87a6a73f172c2dd83850af64e740ce875b02621c020cec187026606729cec1870339) (ReplayFast.packedGroup 6 0x1aa4a355521a8d218c2a7fc8330012016c869921929fe05fc4195515900a52bc06554c980f6037a419c833299147ce397920e9067478c00491ff2a2a0fa48f994bd106550160ea83132809546e3578c7eaa2b00248f1950b844a0ee2108c1d5042206a2a7fc723241d434e0ea90d2a9431884a5054f9909e20a64458828a97f0e842ee94bea99f0e8ca6744eb8c460c2c27554c9a992483aa78c06927f153be089855087770e841dd420183a20802a75c31300121cac38b86d3242d53962f894f0a9935324004430983aa0c22a70c7232431533e26883d6a9931cbc8f154ad83a25322419c72b242d0c261848832a42701dc2a852118bba17fc3548630a1a7188ca7c4f438e4a4862439c6230e2121b6321855090cf1abc318414b8212052a004d21104d200223e2c05129590f7e2b884c484d3185c107c3ab00ba0f7a004c20f009247fc1d1921100b2016c02b918523a6434c0e886110012184c30a92152432099c22384d905f209a2004c7c5242200248ff950123e60f9c3f5c17f241d1f168ff820f00b6474c308805721a601648c28049074648448f1821910b61f243f8880b0f8a184c30a92152432111c26c83d88f8b083c02491ff00b2461402d91d323c6086442d87c90fe221cc02b90d304be1844908863b0c7217a490994e1088e18fc352868c8f3f22144334269840653441ec420fa3fe0024908820f02fe483c1f3826923e6474ca8081d100aa1844309861502e605e490a9219230a44d4267810905f2052c3cf886f0f8a098410147e9811a099c3c180c90f1b220c3c647cf90ee21b23dfc23f0bc2105ca8a47978f9e0a92107d1ff041e478c907921129fe0024908920f07ce54048f9433783a2548a107c20f23fd0c3e2f687ea841f05d41074007800e051a107c20f23a601548f18219230a1844187921909b252b40bd9134861f083c8e9805523c608648c2885b0f7e220c3f482f302f644d418791f3297a485c1638336861f05ec9088615041e474c02a91e30432461442d87c1110a1e5c3089135295a00c408484cd061e533ca90430fa30a04248f1849d02420b1ca77420f84d2083c9074269801248441f3951923e5083e8f1921129ca484430c91e3061e09a4908861903aa18e4106820f296a0e4c90b85bd230a434c8f18f4302f606a489a82eb034a542c1638bcd0a321c42134d21123c609a4a72d4e5243253ac2f5951aa9d74844830c6190c711fae25d94ea87c322543f5834484d3484430c91e304d20c3e90c94b52a3509a6908861903aa478ca8c8639041a083ca5a91f30bd209a4187921724260f8401b8035226a0bac83082512a160b1c20b823f198633142b8843e87c348442f49213242e16fc8f18f4300de03f4067817b20c20944012913505d608fc08b950b058e124c6624009801201741f047fd8c2e331a1f0c00923fe1ff402d91d300ae016402490d3230a18441f0552f8c2a18e42de8712aa5b04242518031024154ae1bd82ecaa1717b42f5950b23e51ff602d87fcaa5317a432086b50cfd548690b9517858e129c09054dd8c12111c1ea54cf8bd61b4c38086fb0e2e0ac41bf82e490b70bcca74400990b6002290dc6d30e25216e073806f006a03d48304009a422505c00444cb83aa20ca263c4c70a6e132a153c0552a2d002690882a7001247fa3c8c02d0212128c0c8811e8293013c1d184d1034a0f5c0a48805000e21dc3c880c480133d0c004806f007600dc01a817f23e644d4830920f09460644568951f147d002600481732309002600491d30c22015442d9061074605fc0bc806d241e44d42688109005206441eb8803110a1e5c08f849d094a128c90b91f30bd60f261d483c890b703f486983e1834a533a004c63b0746075430c9435041e18e4a5a918505e20c2c2eb85e9242e014c90c92130da2183426c83e11006201c442886f10b61e7c0a5800929ba486a153c2a70bae5482a93c3d52a4b0324a578804aa4318e430c87fcaa3f15d40cd551b8e42485a153c2a70ff953fe30a94fe8ffb474c8f187d384320ee61ce8c72854f47fca8d906123c654648f9802d0c3207541068259074618ec31c869f0bd2484c20b83b90ffa212c3e9823f073a0a9aa8dd1e323fe546ca8f821923a5547e30c81d5041a083c1c9803523c63d0c037863901fa17ac8699217073a547c8c283130e424862a8fc141034a06a45f0551ba3c6546ca8f95212309548e0ff82a90f9f1f3c3df5521a3c605d490787270e5a486490b86150da61c4c0ae8710aa3f474c308805523c60e8ca8782f3243253a430a87c90fe2202c1eb84cd2a3b18e42de8710aa37075430c820f2a364614189921902ea1c9c907551b8c320754107820d072605047a18a7301fa434c0d481a51725546630c95008f37220c3cd550587525412a8bd4db29a251d60e89474aa2b18fc32e55138b8e1724012551184b2037aa87c3a305f20f84a7494d1a9a22022a82c0412a09543630883a305e20c34a7491850f9213443f8880b07ad542e2539216aa131b5c1b255078e9e1d82188c30f06220d92a82c433078d540e0ea820eaa0317b431c54758c1e51d2a7fc727243153f6320867ea9f7098434654f98616083aa7bc6b50c261a5aa7ac6b5281153ae1d494eaa9e71ad434b5455a8aa19eaa78c6d30e9e1beaa77d21729db1b4c3884337873a0cdaa75c0450791)) (q (ReplayFast.packedGroup 6 0x54fc90183f323e147ae1fb83f123ed44be02c800927be504c897806f02ea039c0b991e5219a47842c983eb0886384c2d5953523d650dcaa9c63b100a1a7caa9512f80b2504c9ef800900de05d4073817302da22548f290cd23ce47848978593009e180c22183d5100620143fb88250fe611dc23991df0d5a102ca8291e8aab755442ee803110c21fdc1dd5559a40643448e8939f0c0a555434c885f0c6255442ec91f124324812a33d4672809555e30183d4aaab013412f860503fd554e4128476aaa31774318554f8c3a4feaaa6d1e707da4782aa5d0d707da4342a60d39f0d6653041f2921923ed552686b83f3219d551e30186b307aa519ea338476a96343541fb90d68197013412f81ff2962032aaa2c6b30d5648aaaa1d4d1284155062099440aa7f0fb41f291f6aa7b3d0c86a91d52a77184412f9539a8d65012a9bc40b082610548f892052a0b17cc1e354c18d661ac491453df80b20024a09817527be5304a9b85ab2a1a54d4a825537a8265434a9b844321aa164c6458e1f0432133c865920f21b954de900839d0b26373aa9ac6bb0c75530600494c11c22321ca19920f2a66089490e84cf245d54ce1129202aa3f164c645550f844a48729e0c32105d644cc82f93c12411543664383351b91541686c90d1088a481a9efc06f01ce002444a93ad020a4864a8c9221a75a22549108f4307d643548ea93df243d48868e890d1240a0e7410c825f009a1ac419b85fd2a011fa63f491d121a244cc82f9207009a01c40c8802904ce1114a8247e99e860fac86c90d523aa44dc831922100e2064401487e8aa0b032404687850f1d53760488024a9835374a6054ffa932184412f946aa9d34f64a9154e78b164ea20e6c071032200a404681cd0f661e22a70c3c90bee436aa6ec44329a7435439790d6a98348043979202a97f529c56794c10886435486094bf208d5306900905f226652fe2c9819115aa28fca59c56f0335529e07880f7208d4366221844121b1225644a920107da4872a43c53f098951ae40587c903fd50ce112821923ad4f7e10c8611073a097c3588336a787187c10653c183220b1c59e53ada75a48041f291f4a75b0fc41f591f0a73f1acc9014ae78f32002a44ac3f707d6480a445c623290d221630294d291070134a59487f8c0a51aa433c5d910cd08460c4821090ef1d049cf414b8752052a3dfc6a50f7d21d61d494c090df0154a87485b80aa216a42ec71d15cd215e0e7943288471ce421148558e7a4eb205cc45301711d3639c874c83c3073c0f041df839e077a0f2c1cf03c9065e0c18196877b0e841de484b86464f0a0d3c185034d080e0e8820283f707440fd43d787460f5a0ffc1d103fd07f60e881fc90930e5c9e048478e724f7a3a4c7390e910f4e1d183d287b30e8c1ec474b8e721d2a3f9c3f5297d1f9e3f987e68f531fcc3d447ed90ae1fb2422c85710a920be42b882e9033215c40c477790961dda404c84b10111e2e425878a902f21d440b47d990fe1f623e5c87f0f951dd64458774868b222c1a248139116204a420c89510811f7e44a87de8f6721bc3d9482590ee20923d8c8770f611e1644287848ed7220c3b545b790ba16da299c8450a65210e42385329083210429947ed909214ca3bac8430a650d163f6834480171dd400547738ee6002a3b5c76b00151dde3bb800aa933184402a844307a951c60c3951ea87f18741ed5437809e5372a13c517294d508602a94e8863b0eac18e42ef87560bbaa0dc1d32931124639f849083c7178c0f144e5875e1392a02c05528e11d6639e8758a7ef088ca1f477187521dc2033c067284d4f261d49420a7770ea4a1b47a7830e1e9a08bc18b022d1b7e39f86de846b075c11a420d83aa0832204c3ad081106660c381988337061c0cd41a1830e06820f9c1d303e507c60e981f083db074c0f641ef83a607ba105c1d504150f161d483c487970ea41e5464b8e82192a3abc73d0ead1d5639e8754857b076415e449b875e126a0f5c1d303d506ae0c481aa836306240d841a9831206a23adc73d0eb54ebe1bc93ae878f0ea41e343c387520f0a907c065280947fe03294e6a3e701a49fb51e38752506a8e9c57727913d0e02780552195052e21683c6801300248ff814b00aa474c7a181732776478a1eec14d004900267a18059075600241ee920e84af1e343fa425184a20d2c12b5185823206027a1d1f31e86016c8c28053280e47fa8f9cf4300b6501c0a54f43a30a474c8f98f428fdf14cc1a287ef109147ce028814b02fe483c004c05d2822002431094e09e8700248f191f3230a474c8f1800900a2052ca508f42a88b03bca2254bf806252faa35c21b28d553ae02e94d98c3a5042a50c3ab294152ee320867aa777002439794bb241d48662f99504a42f0e4c9dd42a98fa20aa23f7c8570fdd48560d280c6829747fc004814b241e0fbc39787230e52478c90c92170fe21b4c8e99215043654320a5c17b02951fc602d90d28f931fc43e44867844a219aa5dc7252432188c27694eaa26b14dc2794833880a10ea3f5c30306c9052e00491ff226a20cca7f91d30fd60fbc39187292432485c369921500120fbc30183a305e20c348c284d1029652ec1eb521580124f4c90a81d10c060e8c10d826103fe1f243f8880b29b154c60c8808c8fd71fac41955238c361c42a35c1d104c2) (q (ReplayFast.packedGroup 6 0x2ad408b835103522f9458081c31819411e0d280f105d655ac0d48347072a1d6c38a87631af247ba705d17f23161c8431c861523192b3e3b7817f297a0bac3f480092a9a03c4567806b2ae60fb4221957722712b3e3b794bd225e00243f4817f05d65534abc81a5159e06ac29a800b243206a41a3875b072e0e54ac980090ec6082ca6094330d9e0e7463f4d7995be11642218ab705ee482a56fcaa506622afa567d57f07da55c24edc2b7022d1dbe3f4800b075200d48978009112a560c07881a50bda0f241e3876f2ade2ad23b7c571112a06044ed876f00d6296c0d49593068e2b7c0ce8abf0386290a3b7c03500de02543b7802493b7172448a94b5290e06aa3b7c4930b67045c15b82b30675095ea1991e704364732005d12f0012002c12b817b294e35e42d99047219e43042098191020a2b3451f8579033516ce897800b04ae05ec00494a71af21fa482c85b320be110c4ed45b3801244bc005825702f635e4a5387e90ede0e8482c804b00e200b420989db088644ccac88109011a1e0c3c3876b0ff216cca2549db93b62b3c4ef806d00d656624ecc4a71c151dbea5390590096417489891f100e2042401481a50746110c063878f13b21dba82cd059230646049e08071005a104c221804f011a1e0c3c388010ff252fa6bcd4a71af2552454395669af31fa4569804b1af20f94221905d226201c40148191034a031c3c787930f0a1ecc0468463039135e602591f120be5644016841300e2069404687830f121e343d980c708b20722569d18307ca460212bc00b225e002457e8257208e433c86190d51af2434402984d1273e435c0048afd15a54e7e01686032a8253541eb4d7980ba50b46bc90d684af095c543800900162bf4897939f2402461c22181a51c222fcc26c81a9244a0e5438a539f8012529c12b8a8700162bf4897939f242a48340d293ad156a5634a9a85aaa75b384cac98bf2a73f002482c91832302164c22184131c2638242b5843708e715042d242578fd200240058afd225e529c239804b275a00dc9cf8443242a095a9cfd1f12406417c9069537005a55043fc8825273e11e29d6c009225e002c57e87e9294e11cc02593ad240247d490e9063226e0e8c221802d2a8201c408489d92ac94eb690a91f12406417c899802d2a824fcc3c852158886134470851eb89a2134c9054473a0b2461c8c491832302164c2218413005a55042398b3d904a1fe212bd1f5243a418c90a802d04ae550257ed3ad00ba50b48f591f507e64872005c03b00162bf4823958f02f605fca5e90c1219a436c1758191058e2cf4a389595833615e41e2558fa25e2bf4005800921aa563c86b8ad3a1aa44bc8618a8721a2134400494a7020a2b4aac7d0c3007635e4868805309a2180c1eb8807107e164ca70c5150e521274a704d79863a1c8c86e4afd801600ec0048afd150e563c0bd817f297a529caca8d78ab1f2bf4543800b0012563c2d59535156a565aacac4432b292bf6005803b075244bc00487e915fa05ec0bf94bd294e0bac6bc8443159e276c6bd806b225a5666a0a958b834a2fcaa0ac1ab0a7e5052896d12d22fe0b1c8c553c1ab1641626bcc2eb20be478489992092a6e4f04163819b0af235e2ac3c3c7078a17dc262550faa1e479257ec7e9001644bc004958702f2563ca5995932b2e110c8c19591034a2bf2acbc009294e56560828aceab27162c0d55591a0be0644899558f8012529c005958d820a55d2ac5c19122594856831918700e24852ac4c109005201c43b755878012529c3f4800b020a002456784432b03480c900872f23c155d656a9463241b164c9005207a3ca487410e91d4956b11142219206947712fc42c47e980ba504a005c03b0012002c2f683c90fd2411c54390d107d643540bd817f297a4304a3882eb294e433486d8191058e041451d4a8780ba50b23f4c03b001617b41e483c70ae244bc004958100d6017402d87e902f605fca5e851d294e18eca8086130c2a2ad4ab581a903560e5c2a0843b0ce61b04906844314ea2a1c13d8a968fd3560402d805d00d600ec00585ed07920f1c2b8840b225e1fa4ab7c6132a011fa60049583001255bc07687e9034a05e45319587290629d422c8a78aadf417c1f59062a82b06a40d5835106a6150408b9414aad7296c22c8a60956b0c6c175956d2ade55d4ab584431569561eac2956907d608648ea5575a0be44cc903920901da1114aba4a638012296c22d8459088a110c5318a61240e1aec2d55585a3c20fac8f25583a30e0fac8c1400ba25e0024ac0805d00b6002caa555818076041403754b1a1ae52c40bf94bd219a1cac86d557fa40648b489c8443058e2f2aabec40500fd55ee79f8f410aa155e68c483ed2305002e44a817f2a9a05ecab983a307da013c8c4906523ae44e41798109034a01c401481d1028e52a40055577a45a55d61638aa4aae72254901954d297a55c63959208aadf06948be556d834a45faab5c2f305ea4632a9fc7770f8d52fea2585af07a944beab580592a7e50b48978037006a52fc004556b80b254fca16912f007600240ba93acaad3474410c91e0aacf43441f290ceaacb1dac3fa5563aa664782ab0d20304364742a9fd55f001244bc01d80352a7e00dca5fc17500da52faa9fc0592a7d557e02c9412aabb4f94aa85469a8d25542a9fd41327bf) (ReplayFast.packedGroup 6 0xf5e26883d7150a0f9c9ad92ff0bda052aa16c61107de086ca3583d6a83b047c85c93f5806a4f0602b806e950b13441f583d6823f4dcc08f8a8522494e7e2f3944727ce0eea542c057010201bc01d803925fe48d4128823b23ce03d454251e787ea0f9c8f39380a4434e0493a92158c3217bc561d503041a07c490b81ee917b17ec0f8411f81d602ec9b9811f22ee05e495e839d117a2b0a8c2c35304a52b0e07591c5034a299a45ec1ab2b26163455d8ac50a0e2b0a08fc0eb00e247140258081021200a48c28191023e48d412881cf0476228c04587870ee5047e8e2810926e600e4a1c806f27260174252933309f2047c1d184d1117a2b9a906c5fb03dd482e01c81eaa41353649c7520780620e840848ae72a5947be1349332a3d7017403751e7a82e4cca8e6c4cd0f8a47128c6c03b00dd462e397938098db0c8418d82f318d9461e098837d0af24e728c0c72f25792f1e3028bc6887f1ca49c94439887214e421f517f8c22015413084412a7145f630880550d3254440ff512f8ce61b2a896c26d27854376aae8ad2a1b7126436d8116a1af014ca6750d589a245fa867c02d0826432e23a882310421fdc40094bea187013ca1b82652a49430615882e4a0b3188c1065047822e0092605c1a509b2302a25fc4bf079536a62e1867a90b7086442d4b3d967a2b4a6c2c5e100e200b411f808f27ea512a6bdc61329e935e635a86349acf0424a5b4d6188225102639c03101e201c42099530981b17a431a4bf78696067a5fac6d92a452fce2b484c297c30134a7f4bc7aaaa1acca344afd8ad610d2096c12d022d2b4e0169540956b1b4ca914a578bca0eea41fc25f03fd1e761a3831e8edf00ec275c5ed078d0c1e2a085a8819703cc06541478c2a18e2005c147060e05ec0bf800b218243341ce84eb0ede435c30c94b505d6436c1638d668edf542c86644eba19a0e74865821918e5002e183817f02f61fa40a3800b006a44bc00484eb0f3a039c52b8443107e18643b794b52b160bac8968d7a907f013c0048443107e2ad48e6956d1af12ad60d28c8717e606a41ca8da90652372252bd183226647840d2839d18e655a430c876f296a0bac90482c7178d1e760bf800914c62bf48c191e123a203c40d282f314ae2b4c55944eb82fe002427584430f3a016c55a958b172f06a41ca839704152ad65cb80088f3b00240bf8257181913ae8f0956307710c1e3f4830721a244bc86190d509a213ac0a380090b26387c2d58e112a6a4362183c4eb0fd2051c89780090f3a1dbc55a81790fe20c1c2218be11ac248940d284d917ed2f866c28e10956b002455a84432b1654348bf4ab5a30647840d2839d17c11e7689781470fd22ad407384eb00121e740bc83070886013c5fa8d6123aa06946bcd49904be54526b0d21500112fd6221918722fa164caa99498860f460c8998d79034a1854a5a95010c72131c90491f10b7a129c38b8bf5060e06a23cec0090f3a110c6b091e523aa0864a9e4d6180121e742219215107f013c8bf917d043254ea3ced183241a55a40d28c8b2b262e4a275c7e9028e002c01a912f00121e746b090c321ae4354868860309a2014c1eb8807107e164ca708515219e1284391872f21b6437427590cc9ac31e743f48147225e00246b087f11af2110c7088d85242a13649124d85a30e133c8c64d79a306480490691eb034a387cac98bf69ac300245cb958108864854a878c86972f460c8bf918908860894643479d8fd2051c0058035225e00243ce8179172e430c86090d721964354868860500aa13442c983d71006201c3fb883f0fe653848674b978fd2051c005912f001235842218c0d172e48540fd4b97972e45f26b0d5612ab12e5e02691832312086ca9d4ab580122e5c07881a52aea564c55a479d8f3a534c866479d8fd2051c005912f00121e74606d55917af110c6434b97a3062bf6078946295a70e540d44ab581e2295a3ced563240e50cc90a917e896b0acc08b41fba43a086c8ea4147801644bc00484b515fa05ec0bf87e927be559c569804b034a35840fd805b0c321dbca8194b505e20bac55a844323e244cc904810900620b1c2538147024250743ce4ab5972e0ccc5e541fb95fa05fc0bd87e91ac22b4cab381a500964f7c01a8c0d00d62ad45eb844303f644ca5ebd3df17ae324630a951c97af35845699567034a0c6c5eb81ab2b2614fc29a84c90a3d2ad6a5a85c70b92184c30a8ab506362f5c0d595930a7e32426b0d1e107ca477a648cbd703520d441a3811705ca009404a8c9108c636146db83251939324664883351ba92f5e5eb832d172d3036569956715fa0694078817f02f6012c5718443226647840fdd1d102120bccab4814704be52ac0fd44b5a25e002425a90c3181a552c86883eb21aa05ec0bf94bd2a32430486690db05d6432c16382f32ade43646b04c0d80ba50b4a584acf9a7a05146894a6380b601ba44ac61529d912d60059219075200d400487e9096a05ec0bc88952b0a03c42f683c9078e04e40938a6300d6025491081d50049298e004912f2b060694078889514c606a4ac983950e2a35e23b7c05b0c32084225ac7e9001600d489780090ede05fca5e8acf0bda0f2425a851d181935866b0831b1c171854a804c0d8bda382c01a83c7079215c490c83a9034a411c0358095014618e42e48613004a)))) (q (q (ReplayFast.packedGroup 6 0x2340c885fe85531a7c35f8631271e218c13282a88913031c3c5817b090a12248bb840b0d3e00c4a2593e50c611f4e9c087d3272e031c3cd935b0b461cac9c994bd25fe1e2c11280e70206040485c9125005a55541ce87c1100e1fdc34f862b2896102c24147d3a7024e5c063879b26b6168c3959393297a4bfc3c5817b22ee1f4c99983e900aa21fc9c786bf09111f4e06382250b5e019c8e687e88f370894063872b272652f497f85af07e61acc86e90b9006a554443187d10f3648d42fc87d324ea016c03781ef01ce08dc1ce82aa8fa70894063872b272652f497f85af07e61accaa8885f0d3208040ba91c48f3716bc11280c70e564e4ca5e92ff07e61accaa888610f6e4fdc2ffc17b22ed16be2d793810bfe180c3cd45af8bfa1f249ad85af043e18e42f792348f9318ec36393968b5f16bc93a86110c161e6e99994eb271d16be06385fd0b5e0c84818902d00b654641dc92ff02f652d491a803322ee0bac9c9879b0586129c63087bb18c60f94a0c9333077a4fe4231851718c91ec6015823b288d1e6e01882c303c9080602882f304011e2e06385dd0bb64bfca5e93928b6312b4415853288ef17e40f8414985620e4c18c411f8a6a13da063c14900ba031c91a8039023e07c40efc5b92821047e0a4805d08ee4e043e480c7246a00e40ef811f0b623234a0886250c3a49d49c786cb04c2040c62687890b7207ba3c4c37b279516c6112821b257a49d419c84ca88ef09a40a4443f814a10e20efc14900ba359c0a4805d018e48d401c83ab023e4dcc1fa83f725fe4d6c2fd83c9020607c40f7813906f61fa4129848f06b251ec0e3c151022d05260e381df2666031c91a8039023e039c9b99031205a17bc0f8837b077249d4308805502920f9c1f592ff26b6478c080810308fe11f489290b9279618dc12f80710c264e3c22380c91a7e52bc283880507b105268169031018e48d41dc9275007217bc0f8811f0292449407e843f0fa64af221fd0b903be0dec99980c7246a4dcc16c817322ee06648e284f9032213445ad4149a66640b481880c7246a0ee493a861103be00e42f781f106f6047c073937304be10fc9ad8103279631340a482192866471221fd02d2062031c91a83b924ea17bc999811f01ce4dcc221859328ce1a7c35586370c264e3a1dcc03900b6485212ec5ef03dd077e063923500724dcc0f785ef0bf210fc9c041c7a702031c91a93730e524e4c3979439257906563db88610c61031e9b9811f018e04049ad80fd03b6094485c823b032a4ccc1f581c7238a460461b419580ae5364a0b935b271e1aac9c086cb07ee3392063c11f01ce44940ca91c500b246041dc935b020642e4015823b018e4ccca0b93810f92215c3da87b90d321f44aaa82ab24ea0e7412e40c7a24a047c1dc935b020642e4038823b0056076c12880c7032a47148c080e726e611dc9c0876f0816023c3c587bb286e077a23bc3ef186d0ee60ca91c5230244949b9859300b20ee4026804f24ea501c99943b980b20ee4221844524124cca1dcc05926e60ee49c0941726660fac64343b9823e039c9b983f70d66551c23b933310421a64aaa8a8484bb0c2495e4195a24a4dcc0ca935b04ba4e0413183b907d647ba1dcc593034a05049d64263888647ba12ec11f01ce4494025819526b64dcc2c981a502820fdc12e933300ba4eb4222920884bb110caa341c782824dcc99984f909a20fac6714195a24a076c08f80e7020642e4128823b021a45dc0bc92bd043e0e7461a410d834a01c411d802b0096073c084819101161e0c3c4878b0f1a1dac3d987bb018a16c40e38283288d031e0e7811f26e64bfc40591c5018e0884109821f270249d495e8619021a04040819125217205e4a5a804b00e245dc9c982c9240d043640591c526e64bfc063821324ea016c11093810c32540c178820d04b2087c95e80330bce076c08f935b07e2043489280fd2172094421c81938476104c66f410da6e60fc408f80e7034a001c3fa946b02f245da003c04b0f1a1e6c00380c4818f4bfc9b9811f00d6479c97f9373018e45dc251811f00664e7c11d90b902064d6c086951e818f05e4063410da5fe4dcc8bb84a3191215a4261810b8a7e1692063c80b238a4bfc01985e70742073c08f80e726e640ac81792bd07724d6c0808103224a42e40258071034a08ec1ce94470f6a1ee43c6876b0f0e1ec406380c5021a042c045808f03960ff4131825d032a064c2c887ee87734dcc95e92ff07e20ee2405d2ff023e4dcc8c0880b2172040c9ad83f102e64af4a3180330bce51ac16187ff0ef20792405d18100b200cc2f393730476511c3dd941928d2479c9b9411fa6e6047c4059333231650b491a941d004e00ec01b803525fe45dc85c83e7094608ec9cf546b89460eeaa1bc16d02e650daa34c3bb0946518e0b69176a86f4af41619176a86705cc95e542d8072507608f922180b201ba8c5c059206240b48c09235007205cc95e8225043248828c0c2210426087c9c0927523fe4af26b3d4172701202e08f880b26e52a1693a83092301202e0b992bd07ae462a403c04d04be181419b47c98d5248221ebc059282d047e08f90b9006a0f5c8f5933287af4714a0e9125023e42e401a937307ae298c93a43d789a2012c01a825f0c2250b49c083d7100e202ca5487c910b64af40bc8d6722ed) (ReplayFast.packedGroup 6 0xa3c64755838146066aac0c7610b4d55fe2c4851b0b4955a637395690e9955e60408198aaef15644235575892e045aab9c03700dd55c6030820aaadf18b49c3556ba37a069488d53b5a76a2232ab4c887111a0f843ec8238aacf526439b42cf86de077419982ceaacb04c40cc55638bea07ba816c5f1205a19faab0c5630e954ebe43e93aeaabb030c0d3555980ca082a0f6c5f503d94e4e2b49392aaa7107c2958594aa9b04640cc554b8aaa143c2ca47d58bf217d43ad4531859a1f543ed83e1105e14c425655498a1e12b23a6c65b0ac61d32aa3c38527d955062b18422aa7b19a42129486aa770e140ce4239868208e41655539823212aaa69c3fd083d52de2c485a8a9331e0444053b5905612b2713c205292135f6342937a8cc319b433085d4865f0cbc5fd42fd855e0c9c17e432f865e374a56cc38101420664091812f00d651eca874ad78706526256ac47d0ad61692566c09d01260092559c2b105d12a8e23e80a50cf2530251fc541087522c641583fb09520ec421b440d881a12a2457c4370fdb17cc1e447ab8fda2242197d4b7037206d41c08ad51a6215bc9ce9403154604c456887ab15660abc19747ab836a06e45668ad51a622a8c1c0856f273a04c4a018ad1115e22c43d5832f055a056402d8a7329220a0c9da432f8dd229cc1978a3f15b2526456b4b498f0220c256ac1bd1c512b361908ad51ba606d40de81b9159a2d24a6983812806067c9f081991c36154c7138119026235f415795378dd60bf2551c3811a6215bc9ce813115452b366e98acd1a6252da566cdd303722b6a51fca3f15460e0405694030ade4e745668ad10232157417e5531a6e61062a85c3fd08311f8e2b787ab8f4e4e7401e80970246009217ec3732a15069e1c88585028a1c2c0d382fd0fc61eaaa92c51b0b5552662b69498aa2b17dc1e34b5d8ade4e7256acdd316ba06d40de81b9147e2b541c0856f02f24e72698c3811a612d765ae8dd3070252da5aecb5d2a2a374aa8fc493022d54763d48830aa2b34c4a5bc1b516c152663ae94b69b5b1d7424085aa9a6315bc90a4b5d96920e046984b49a9322d240de8b5c9a6352646988dad037a3664a8a8b489b5b36b45ae95158672543a698c22b2a2a373c698828319155456a4c81bd16920284a88c1790331543e050819904a60934097950d8bea07c2a85c2cd0fb222343a454ff891e13d2a7ac0a127c153860fb82faa9ab02840cc54d396ba028456a54698ace51a2a67c06b01c911361fe844ca98311cc21d54bf80c2009212dc25b05f552de33893eca9632244a56c8450b2952ae33980a504a552a62af8846a94f162c3765499836e06d46e7539f872e4e7aa43c6d50e0151a615783730dd6047416687db0fb21dfc44681970e9a020432682528f5b161c0a283cf0f5a069aa33c5e90cf6170c31946499112211a03ec25300fa192420454638abe1b943a454378dca4ebaa1ac3b10232130a5c1c65b170550ce2c4851b0b4d50b641584a8a66f0f3c99b541d8a164c8a9fbc53f09814e4e2c49392a7cb0dbc2ae8089275b04740cb539f81aa539a9cbc51d0ad2169a3d2c7a5032d4e4e28b85a6a71f1dec44647a5902e1e929c0c621041d4dce40c8890a6b717e40f65333911a1dec39b52ffa22606948dc52bd8812154293ac65b0846022491ac88f102e107a90ac0a1033d4826126822f0cf5481e715862f196147be0c89152a3cf17c437e85cb0cf5473625e8684a38b010c0f5518b8ade067a3d8c5e70f6146062f79177807207ba087c05f021d44b630881fe857b044415e5125846e0a8a85cc6050bbe1acc318503180c6536252bc4a714ad210e3be8842a05f0184896502d8b961c02815c03f03dd139e2fd84e6998f1af466347ef80861fba36bc6d70579001e0d280069acf07bc10692172a0534fe032943499cb010c2fc82e303e1338e02083c49913177c3d84c858fa20a9211ac23506c92e362e585bb0e01139e02383c889c7139c271855096b717ec0a54a858bda052a51dc0451475052e020814a9017107c40b88428c17182ca5647ef8bde1f4e16c81f085530ac418c40cb8c4a0832063c6b307da18c2046c0c7011a05fc95e408d8196023415440cb806a1fbc06587d3018e01bc0ba8057238a4494ac994448fdf032c3e980c7011a0aa407e8175224a564c8e2839d0f3706945c8408d8196023406385af8bda1474a2b42a9a172032c3e982a926b6031c04692ff0872104c64283e52666146c543426387ca2f82065c7ef011a0aa49ad80c70f36449413187d30b5e0c84818902d02ea47140d2806b02f6032c8bb9275077218641089235296a0b0c1758b8c8fdf0234154935b0f36449413180f314ea1f4e0469031205a087c10c9235077249d23cdc0570f3600d43e4c0fd00dd1e6e85c82a926b6031c0bd879b246a094410f823b186e30ec22c8c408f3742e48bb8191011a0c840639031205a00e41dc85ef02ea07c40f79275238a0c6c1bd821905e60664587478b807201ba2ffc6bd0c75122635e863285531f24046c0c727021cac9c994bd25fe0aa499983e901190aa63e994c724e902369c09397018e1e6c9ad85a30e564e4ca5e92ff044a16bc0468101091102368929381272e031c3cd935b0b461cac9c994bd25fe1e2c11285af0912039c08190b9005a01c41ce82a90906102ca2587f90f0e)) (q (ReplayFast.packedGroup 6 0x9c45280391e96570401d8fb11d3a408c4b087b1129e1ee43e8941720260fcc3548fe912da3f0476a496981ea04324b0c35f06aa084c1108f712026186410682ef04e9253e0c4832e8bc701c4075808e804f0d341af8253114a178c013823f030e00ec01b894f1de603d44adc19100da28e24a7c53d0a9e00ec21e8037007208fc20b88691dd2253c77d86b119de30e466f821307ca3bb477b861f2b7208324a7c4170a7a153c21e94d919be3bdc1f485ff1e0121a60c38960804f009c01d8039006e3a24ae08e7d129e3a6430994b51cf239f4744834d0a7a0d6c2a58ea505da1324434494f8bc21abc11088570f6e2184a6c8e8d07d2180c3184901882e3612435c86b2832512a2f1c8a500da06340c4835f06aa178c06e827490d3129c1648cc48bc70d341af8253114a253c4ad95c1120239f42f1822104263a644ac8e808bc7178c01d86a50c7e009c0c38189288e1ee443487d10cba570c06d8e7504ca2c8c5d281b30549036e0c6818901b5240629e854f114a00ec21e834d06be094c4a7895b0d4a18fcae0818d031224044b485e303c61ee443487d10f7e1974ae1896d01b63afa4b6c26501d60a924b4c03b1e76105c61c4901807625a44808f3a92d300ec110821319e6105c7d689591eb9256eae0854f0a7a3a847a7803b087a3ed420b8c390442084c4ad496183222ca24adcf75202e256630c820c929f00e44524901882e33ca452c34d06be094c4ae8959069a0d7c129818b06aa06344c695c112b6253c13a827103aa00941d489612b86229475086a512da56ec74c86c71d5922960c388d7031224040428417114a571c24081b712d12586ae0818711ae0ea474e8fb1010a104c45281011fd1253eae0818b031a253c4b0902304c23dc40ea80250b8e08324b0c94f031a0624072818b031a57140ea802507522582ae3c3a912da1a947da55c1ab8e570474e498d92b20d341af82530a9e062c1aa853d031a10f41d4802503aa09c4ade95c5129e571c4c68e9cab8f08ec11f8f4aab8b5714132825f1ee957162a785450a7a152c75b82611dad56f60c6818901c93b8e7ae825f1d7d26367408e751cfa097c11e894e92bb062c0c6895c92df3a04109821b1cfa097474c495992de0d341af825312b2153c0c5853d031a3b8c11e823f1cfa074ca128025087a3a241d58e8d131a570c74889d787ca275a4c6c23f031a062c11e8e7d284a14f42a7843d1d020d7c1aa8fc104de39d44c6825f0cb625f24c6c5cd0b8e3a041af834d06aa14f41378e750d2e097c35f93ed13193b8e4b7834d06be094c4ac854f0a7a3b8c21e95bd12b63f04ae1495d83de074c2df802492b7062c0c6895b12ba0092ae1d5c3082a104474455c39d22105c7d255bf8316063449bc935126e0092adec35f03160d540c6818904de253c4b0802512be23f4ade895a92c306244b0895d120256f60618ebf082e39d29d5d3ab0442086c79a53ab9e8e084c7b64ee3869a0d7c129818d03160ea401285c10a9e14f41e3843b031a062c1d48025031223f44af85cf0b920d547e095b50d2e253c35f80c31dc53f0608093e292df0d341af825312b2153c0c5853d031a3a747b893ab004a074c2e085c91e96084cade8fb128223f441e3843b12de1f043db8c891f8156f67b881d31e96084c74e85c90f621ed434c896f28223f424b7c18d0312184402a896ea7570d341af825312b23dc474e818d03120ea41d58fb11fa200b430880552b7a3d2c11d85e70426511c3da869912df20fc0ff94df1da9036e08080da92b3153c0c5853d031a075401283a90b7e10f44b78e9d12b207bc7a5495987523ec42df861f047625742098fe912b23f06244901292b30eac7e883a912b23ec24b7c53d0a9e0ea421e83ab2b7e08f42f1895d1f823a24746803312de3a64357860307d208840ca885692df14f42a783a9087a08f44ae8fc11d121044748861f069a25ba7e0c23d0752187c1a6853d082e10547d28fc11f5a25be35e896d0ca625bc9d5875a9f8308f41d486af12da1afc7e055bf8b7e0ea4adf823f12ba105c0f78f3aab7f07bc73e55bb869a0d7c1298e9d2b763a8474e85d9069a0d7c129818b06aa0634740827104c2253c11e8e7d03a650940128e8907563a3402a83e910fd253e0c5818d129e253401255bb831606340ea802507523a24adf95bb2b8308f473e55bf831a062c0ea8039004a56f62df81eeab770eac746895987d2256242ac57306fe215257dc1c515f556e63489410ab6f17cc2f884c0ab6b075c0ea826eab674f8401e958482cf05840b38024ab6308c413a53a18aae534a37ac6690cbe175232cc6ef0dea1752328c6590ca24e820b4c3950b1a05a40d655af8b8a16e438055ad872a05540d448378b1a055c0d5477d88961df441b55ab8b1a055c0d655a9872a05940d455a78a8e150427b556d8a3255b2ad2c58117e128f651e81b714a92bee0e081bb15f5568e46d81c1115553f635c94fca7434e8431855a18c861022acfc3850ead48d62b192350e99551e2bd9546ab0b15ecac2559d911a1f64167558d80c613f26e4c57b2b1909de2298dc884e709dc1a98272ab3704cca38556586fa5592211c5572962108aaccc48d1081565e36a849aaadb04cc26150cdaada4332ac8c4810ec1563e2b793b6ab1b04c4ac2558b81464f82ac2c38527390cbe6e9832f19ce) (q (ReplayFast.packedGroup 6 0x941d58e8d0886041445c460183aa313c74483f30d6639d40c5818d1cfa0884300802507563a3422189468c0339f411081d5189e3a2401b8e7911c2434c75486012ab6128c0bf8e9491c300dc73c8e7d069a0d6c74282e50586318242bc8570a9e14f40c981d5189e10dc1af818b069a061c0c6898111c23a447f68fe50d5224641d580cb004a096401c824d001208846448b0b18721ee40428c849233215c4708fe5032607546278fa5031257847e248e183260754627818b030e06340c48b3d007200941d588e11232104caef88e492330eac0c38189136a23964728919036a26e2470c54f0a7a10dc0c3818911c12cf60c9885713020754627835f069a0934a03854f0a7a10dc59e8ce9187635e42098e7d04423a626bccfad04423cea59ed5df136a104c66f83e507e63f324dacf9f08823ed24c0c23712ba26044bd495d807225724c0c1d5189e25844c083f31d3208ec7a3498183aa2604a0389509303313c4b083cd130239f474c95df0442321a4c0c0f90476104c7a38f4f167a576a4bdce91047600224b0c9811d11244e30c895a800b104c00248e78d8218d242bc1930c3225820c9c19312fa064c4da834d06be093442b88e72756244c81889518a9e151429e854b1d1a08ecabd4913830e56fc01b90311dee578c74648e79af2064e42b835f136a239c013835504de25ec0c995c512262544015823b12fe32243dc87bb0f0e50647508ad31dc53a862f9803b078e102c2f18ec5007625ba4bfced104be3db24a8cf3504be3ad2489c64129ed064e4bd835506be09bc42b834d136a09340c985c9129a08eca088f3e8327239c4bd835506be09bc42b834d136a09342a7818b0a7a063462784370326244c0128951275630bc11d8f3b07e63d1a4a8c54f0a8a14f42a58951282e25fa627c18b031a0ea401d8024832725ec1aa835f04de215c1a689b5049a153c29e8437032631324bfc97f1ec1064e9d5854f0a8a14f42a59417032625fe109957a92f70d541af826f10ae26d44738e8d1d0239d473e821304be25444b7ceed282125462a7853d007610dc6288c4d08a2313a42bc9b511ce0d7c1aa896f04de215c7408e751cfa084c221825f18a1215e1aa835f12de09bc2a78857069a26d412688e7004e14f44a8897b086e3a8420995d701f23cd47a18eb50c22110c038825f2a4d25ee1aa835f04de25440c5818d00763bb401285cf12f61a74ae24951831606341f28ea100763bb401285cf12a253ccae2894d12fe08ec86c4ea19e763afc7ae823b0886097c65b496f90ae0d341af89b5049a239c013896f12fa35e4750894f07da3a961f28fac9d43062c0c6803b004a253c4a8c34d06b60fb41f587ed1e8e400c25c84bb0476406c78082ed059225426bcc0270bd23ab46bc497d86be0d54aea496f879a062c1a6835b031a3a0473e821312fa512401d802512de3a644a783eb1d2a0c3ca5e8d7b1cf23a9417695df0592265a4b7c2130c2201540c6818907da25bc85c497d92fa3a244ebc5f300760f1a4bec61100aa06340c483e522fe3a84a948e990d6655444b7c85f0d32537c0ff4857869a0d7c4da824d11ce009c2a785450a7a0ea400a85bf0b9a10dc33f869f12fa3a247408e7d12de0f9402a8611006645fc75095290d6e3a64aa8886110be1fdc3db86991002510442b81ff280a09f422985a9138d25f64be834d06be26d412680270a9e14f41d48437002a239c1aa95bd04e254a49d595bf13ae260611d8f3a92fb17341a6835f136a093401385bf0a9e14f41d484370cfe1a7c473835504de3bcc4be95c52a524eac4c08f6d1eba180c1f690dc9303184412f8ebf07ca3b4410d90dc92fb25f44c0841308863afa779ce811cea110c12f8980936b239c0c6818b284a153c29e843703a600e40128913004e06244da8d851d1126d60c6818b03a600e40128eed284a17d44eb8f5d0072061c4da81f105b23bcc0c888d5043618e47d649b59f0208641ce893e92270eac0c381891d1a3e7c20988e191c2244c0da89b4926f074c01c802491cf3d94748818b030e14f42a5818d126e086c10982191fca00247c481d3284a00e43f79439004a3e9477d8ff30992129c0c888e6926f062c0c3818d031224dc0e98039004a579646a88fb036a24fa49bce9106be062c1a6818d049a002411d8937030e00dc77d95e383222c2a7ffc6b71ffd57861f4832e854706d415155dfabbe3a32002c3e5005a11d48678823000a1e1404755df88823a82aeecfb51d7e40bc7ae55db8d56110423a55d9828e13da0c9cf651eba064c79a55d78476337aaeac2712b79574e66b8b25036e2ea254dca9b151a2a0c1408ac6951b09f41458a8c953729f454d82971525503e1af8355031a0624072940f05dd57462e5868290ff015443f50c380e203ac22390c2ab9f0e740c88b10ab9b1adc30d9408991308846444aad8c822ab2ae5c30b0e2557260368a36a91f062c0c685d1291d571e2f995c388560f1a4ebc41313ad56ee49181b51385544ea808eed83160634a894ead86be0d540c681890c26186413880e49b0b0f941974cc58b861a0a62ec6c30c7526362f4896d8d8618ca4b0c02712b717a431c48a585ea3172013c8a5069a0d7c129854f0a7a009c74e803b087a3ec401c95c112c23f444ad8ed51f823fa420983e519bd256e01b8f05030e03ac4ad4961a9b2) (ReplayFast.packedGroup 6 0x85c7b449f99eca085c7f2499787ce0cba187cfcd042e3cfa013c027061e015c76a430f804e2c2c05d8ae71ee227e47d88027001a0c3c7f4835f069a0d540c48b3d132e040c137825304be48340d295c11749265e0a08ae71ee227e47d8830f1fd2061c1aa835b0312265c74e81a5146a064478281791f260c541798a52967b27e47d8830f1fd2039c4cb80e91d392c6e0d28b8a95cf016c01349f983120cbc013800d06be0d3402b805b00ba016476a8f711fa23c9c30883e907ce404c80389f904ba094c1878fe90312040c0bf8f93043251124fccf27061e3fa47b8835f069a061c0c689f91d3a040c12780ae93f33d2c0d2807101d2084c4414997806a10b4a3f4027861e3fa4013895f8206238e01a806e861f062419789f91daa238c7e8844315ce257c7a5834d06b606241f683eb2026401ca5e830f204e0bb478282c91796265c0d28c4f1617016479348e395ce238c74e804100ba25ba573c95f089e14f42a7843511c63a741af834d030e063401a824f016d27e64af88e31d3a113c1af834d049e03f42a781870a7a063405a80af008210d24afc94f12be238c74e803f069a0d6c02e8fd107da0f941f590131f62401c2f7830f29ae07c44f2c17f05d1257e4718e9d007e074c0c5818d284a00941d58fb107ca3f42471c8e31daa02044fc49378316063449b48e391c61114221902329d63f42471c44f0a9e14f4040843b11c601747e8895f1f6201747e88189065e1dbc1f6901292bf104c1f28e0891c7113c2a7853d010210ec0c58187031a238c7d8841313ca2b9a471c08106be062c1a68187031a313ca1288e313ca0954044895e95cf27a45b18025006e06447824a5f85b213124fcc057004d26de0db8be2936b31f458d81b51739260e10b800893033fb43058f6492f7159c1bc874a92c3043402e817f0ffd251e086805d1d7e0fa47624941990e31340618b92926b3b441f68ec49233235c48ac44508863f52478c915136e06f44fc40cb80d2032a470d0d309ed235e2a785450a7a152c7648ed708823b123cbc2610f2e182a45cc31504320bcc624412195ce048245ac23f0d5e0a92456c4f5034a134452f48a1888e34f20c9c0db01ea03bc02b8e7481b7009c0c9810d01b522760c38189113a22840da88ac90d33a2474c83e91d19215e19787ff90ae1ffc1f483f51f91215e7cf8fad07de3ea23ffc8571f9918062df85c1004904362f9803b2b85036e06d860103260d7c1a6810d03a6075412693ab126a25843ff823b1f82075474083552b6a39d412f89388fff17240e9941110d22502086c187021a00e401b87ff116a39f477480f50322572245ac10d069a0d7c01c824d0ffe22e401b88b5047639e245ac7ff069a0d7c0868039049a036c0c38189116a3a24036832f07d20fd47468e9529b2503c0ba8e75288a39ea45cc18703122e2458581b300da29a245ac23b2bc51ffe086803901b618044a793ab280e22d2086c0db031a062c012810d0b7e0eac300821b044a3bb40c4832f116a07c445c83e91eba1ffc7c048b99ec21ffc7c248b5844235e4434c3e91e7d1ffe19c9502821b061c0c495e481b7043462780da821b180474c835f069a074c00981d5049a3d1c9d5823b2b7d036e3008e990326009c1af818b069a061c0c680db0d723f0476887ff10d222d41268f47021a08ec78088d7006e009245ac18b030e063401c802511e20a7446f410d81d64eac7a3861f043e04347c78d3f1e4521a60c5818d03223c0401b802507563f347d6818902f60cbc42bc3e720051ffe3008e9903263f04768818b031a06243ff81911e0200dc01288fb034a05b479147ff8c023a641af818b069a061c0c688d5004a00e41268f4704762c2a06dc6011d32009c3ff88570c02405c1af835504ea3b4413280da90af3f040c940db8c02405c74c819306be0d3406d80cb041a3b447e68eed088e00e41268f47047632da3ffd0171f5a0d7c0c583550a7a152c0c68f6d04e209843ff93ab043217d401c81f11f1e0094a1c82d92036132478084a713051ffe0c58187031a2c3449d8025006e06447804601832631740134193804e215c30081931af63f920c9c19303aa313c3008fa5031606343ff8039004a0eac7e283e9128608947c490d3287251e47fc47ff8c02064c42b81d5189e3e9401386410a9e14f421b835f069a152c126897b00120884adf8c39006e30dc7ff83b30cfe30f42f884c88c03064c0ea8c4f10d222e4300877987da0fcc7cf4601917221a40c988570c3e083412c860101f21a1c0ea8c4f03ea1de47cf95dd0c06013c03884432a4d1de60c6818b032607543bc802510ae40bc30080f90a9e14f462784370826041445a4779917221a435980270326075462788571af640bc30080f906be0d3401c824d11c2104c56987f90ffe20943bc847519123ad42218f3e917321a4013819303aa313c42b861f1af60834817860106be062c1a6818d0756009401c8037049a22e44708ad30ff21ffc3c3877919123ad46398ee891c300e44b08d79186d22e635983f32b7225846bc8c4290d3009c0c9854f0a7a0754627843710ae35ec817860106be062c1a6818d1f5a104c45c83ab004a00e401b824d1e8e3c0411d886891733b446278fad1f9a0f942218e088c03215c01386011af63a62300c19310ae40bc73a80f303aa062c0c686010072))))) (q (q (q (ReplayFast.packedGroup 6 0xddc3a64951870248524a7c21b2aa9251e22386a50c12099431f868c90934ac438e87250e464aba333c18910910b5616a8666861f17dc1874941808e483249dc57b2b3d24d6023941a924f162c28e85a69243067cad980b28ca3195c32847e387021f8a48cc0a12ac92456051959a91e33a5c74a855091d30df40ce412180e200a409048d782aa0e5418a4869a7520cba42bc27104ea01cca5f443186da518a213c579033d0cfe33c87588603109c218855085ff0c0419f82fe8efb160c246877d09b9199e08886d6897f17d412481ee861f011425f4201a1ae534410042a58be25152131c74f0497168c3af41ffaa4207fa0c9c1b51bb5009e0c982a5004e253c0358b6301b63bb449d92192822092c7e48fc507e23e7a125c24b1f520fac7d2424b87ce0f947f04193861e0a9412580db03260d5402d835f00ae09bc535826300ba009c4bf8a730ffe043447483ed07ee3f22131c24b061e009c6bd80db00ae0d5402d835f04de571446b424b96c60a9401381870a8a152c0c6893b015e092c90c82370cce3bb4024805d00b6015c02c84f50016215c3ff861304c5215e0c68187015e08dca3f840b061e215c4934667804e2d8c90c866700dd215e2f388f08ccf2d8ca3f8027031a061c0578667046e246449d804900ba016c02b891504c50a96152805d16c625ba3bcc0a50cf5153e0778c84854b215c01381890a9e0a9406d9219065e1de47e283e91f490a962a78b6310ae0c3c013835f06aa062402d805704de21a47b08fc51d8a555412f86b301e61f0c4a087d10ef20a942f99219046e07bc4a8486990ae153c02b818910d23b241f6832e90d30c3c42b854f06aa016c1af805704de0164024818912820e8c187802707d20fb47d28f651e3617cca2b921903a2555425d8e910f82562477d454f96c6215c2a7830f004e043449d892101b6251c02c805b10d23d847468f170c0a24d24a3c0570312251c197486980b2016c3018189065e0fa44348f5d126a3c4a42bc54f061e009c7e68b6310ae24ec49080db1d32016c02b80591eda3b447918611126b01c40d2888290af153c7e6830f004e0d7c1aa8fe510ae016c02b895b126a09bc4bf844318a1215e0c480db2432215c197495b80b6015c7b68be11da1092e0c3818d049602ba493cf9f1f4a3d745f08ebe91e300cc47848d7832629aa2a7c9270c75098e1878263004e061c0c680af0496235a131c54f0a8a14f42a58f751f6a3fb47ea82631dad235eae2835f06aa09c446b895b12ba24e43da86990c1626040798eb692bb3e940798ebe92b700240798eb49277040c4cb49398066179ca234927861e009c1af83550d6a249c30c82711272036c02b95c518b524e64938619004e1ad41878939001a01ac48c493992fa0d7c1aa827101b6571401a818b031a24e449d8024924f256c0134919830e063405786730161235e0c480e1152e246446b84471f8924860738997032524561af83552885244e00e947291e3512c9f3944691db1774a2548e99eca097c764430f861e009a44ec03f1139239e2f488e691cb1a9c70a48a18c5e0cba42bcb931fc918060ae8180861f0c3c1af83550312215c300805700b609bc03588a11e1e3aec7ac80ef034a097c52848a18c0201ac187835b06aa215c02d831500ae244c4508189034a03bc52a832914a5228610c8eb6913b17d412581ee8c03036c01a86011dda25740c585450a7a06340c4889d004a07549d5806f12be18dc45086c10d6a16a4a0b88f112c2235c48a84471fd9227606d818703120eac4fc889d02060cbc4b088e9079e2392474c1870a7a2484474957f11bf237c0da81bd11d9237e46f81b7138d23a647481b51381248629e8189124e55fc4904961861e25847c249f9830e06244fc48578316063402c80db006a257457393ab03aa313c01283ab031205d442b4ae780b2036c01a86011dda18e2493c1870312243446881c3124d25862a785450a7a152c06d821f12ba55ea489c2191e150c3e2a2854b031205fc0b98961061e07548698c4f09ee244c9fc885693f327e448681bf11a127e60d981b911bd265e217947e861f05cc0bf85450a960c3c4cb85e92bb22a1a4cbc961061e0eac49b93aa861f258418793e3114303f406d430f92c20c3c2f481730a8a152c0bf84f506be0d541ad8189028e0c7c4fc806d1dda544c60686b504de22845ed8f611ed2265c7ae49f9967a01ba187c1730a8a152c0bf84f512c2062c0c68189196e0cbc3ff810d284a002c1878ae707d627e24b0c17302fe062402b805b00ba31cc197896116163c6c78f83eb1e2d2c2e0bf817300ae016c02e8c7300d600340bc853d0a9625843ff8b0b0fda50e42624cb783123db47b08f6907de0cba639c5450a9613d41af835506b606242f48d7b028e09e418f88a117b63dec75b8f611eea111c6054bdb97b63b147ed8fd51f92099c17c84d31a292f6e2a2854f0a7a152c0c48c73206e3b5c17c84d9034a2f6a639c189159e3b3476f84d105f236fa567c267088e2b3c5dd48a18a8a0d7c1aa82790a9613d478f8eb11e163c5c7958f31099e099c4504c3d894e34ea4aec24b12b92e4e7528fcc96c7003459ec03501b518060c5818d0c012c2e59e818913f22d8c585830f1ec12d8e76882171d6d2cf62a2854f0a7a152c0c480092af63ad4585c443034a03c452d4ae7a006) (ReplayFast.packedGroup 6 0x537e01c93c084ab0dec020804504a9293e52794deaa930d641a582ecaa7f14242878decaa6f0acca9b53af8dca4ebaa9bc125022d2bee2f78146947b017c0308ee2946b2bec51e81c3037a28d2a94c4630845549ea9394be9a774f3469d836495a3143c2898ad0a9bf2ea45da827f14a952fea9494bf29be30d2a94ccb518960a44549526584ca097c9325527a99629aaa90c5c50b721beaa89c62f0e6d2946528951317170a2414d8b8a94a3294452a82831499544e5da82851721109e0518426974b2e445da827b1751293ea898ba50512293aa89c27d052a2942a7bd4f714e206ec5c854f7837a071452654f397220cb45ea4dcb8a26143c6e554e1871e5382a6fc27b04fe29c271bc5590aae155471b54d78a6e045a5c4d4d7171609f45c454d785060a3c5d24e8585d21b4c53ecf1f1d0929ae5348a7d051e29aaa65c29505120a6c61744db8afa136a91ac65b06ee48d2534c27d050629a2a5fc28504f62a0aa45c57512a151fe2e885bf0e0151f683c81912295137e26f8846a8f325040f686ff087145360c8914ca8e70774545546b83722f3aa2ac159040a0c6aa29cc7d03722e72a24c6ff238a0662181c365060609ba72dc19d0e0136462fc86fc9b13362472d8d909b131b9c6c4497d8aea25f2a22c5750985510e0539441825e0662a12c72b26a9508e47581bf13853cc60078f30a83705cc0d64bc7a77e2f1c2a8540f96fe06fc6ff5407864e4b0a9fece6f053e32b29d6c37127594ac6ac28123256256b29fcc1dd18f94eb62b093aca6e715e40979372a7cf4f9c0df81b916094f9e5a981b317d536263728d88a7c702049f053b986ce0b329d5c14110954e86021824ca6e702a40cd52b1ab6639e2930c36d0e9548862088e0ca42b4f84ad98921291256c2906c497022e0d742a8512d8c42514a7b4c48d076612a271ec5c52995341e3eb82cc99db33b471e8d070cae39b2676cf690ca633b27b4cf691a090cfe1c1833e9e97008400d8f4aa1bb0e0c1b2425b84b60f8286cc1750359433e32090b98bea19ea859c70b0a0a1cca00cc01f0032037a81bd3fd292a131272dc6e91cb5358e81b8d631ae140de19883271b410b2e15782caa0571ae412846df89321b7a813c499022d408e1cb85c90b9e1a4c7a7501b8b92173c3495017806a02c2809c2b70631401e33787549dbf0e8c76f500386963e027ffc11d0dd20b327fcc6170ba93fce24684aa9ac70cac6b14edf80aa54fc4ae48d7ab5a055476f88d69fdb09347f4c5f51fa13f96102826e9fc30adc1b24fdb807e3f562f781f09fa300e40f84fc98bde09427e2c567023a54da7e0c5b90df922f602388bc9f6b17ac37e4fb180ae037a7d6c253049e3ea601f84769f4b3c6c3b34f938a8210da7c7c03f007a0b927c4cdc10e16399a7c2c6f702723e147ba4d7986fe35e43ad4f85913a0baa7c0c27504e20184a3e40b3802e00340594f7b8e2a4b127bac37f0dee15cc3ad4f6d86fa3db27b8cf4700720b927b6c1311e4e559220ec41d26e655027b4c65b1c75137e29184de9ecb08c404c957c9ec317bc2f582ea9ebb10bc3404f599bca2d8c6ed48818fce22027a7c1d703aa09c2713c2051c4e017c1394f4b81ba56d27a3c2e51e3e07ba780c05728f90596780827282bf05940af802480cb3cfc032826e9e873d0c83e872b21653d0e390871d20f13cfe13a826f1e77187ca814f358ae2508a798c00d01bd1b8e371876c9e571b4c31e86fa9e4f3c7c81582e49e47221ca314f1f85ca17e41744e1388ae119c7094d7985ce17d46bc4f1b8aee19bc3ad4f138b1a06c2787c57108693c2e31087129e0b1c2c2468505028a137a780c6230e253b7e76f83189df714d42614ef78a9214ec26142dd8af6561416e875a9de7015c02d826e9ddb056471342d386b20b4c1274bdb97b631f41428d229dd3150404b807e9dc70ac418a4edf8c4601841064ed78c2a1c4a76ac05729153b4624d85509d9b09d4137861f1d93016ca814ec5872e4ee275fc36d0e913aee0ab81809d6f04e41754eb586721802758c67304a13ab69df943a8eb319bc3ac4ea982ee06b2752c5370a8e10f2750c13905663a5a74ec1d91a753a6610393dc947f14d451f43dd82a60f7274bc14d2a3d3a5691081809d23146424794a29d1b062c15993b89cf3036473c4b63aa824dcc5b14e8983ce5202606d3a900e63032742c6fb05d104ee094813b00493a0637d82ea9cfb0cd41958c6e96c7158c32d8b629cf70cac5ee4e7981ae009273ac125004935ee15a86de9af30b9c174804303dd33b632a8cec9a7f158c2b38b669a770acc0124ce991d237ba642d39d190a067a65bc0612a05321601e80b298e7067c9ce803d29111c5e2de85b90e2d095612a82ec989f07a41284c0d835a4ea402f80de930749844c1935097c301041e54bdb85360a2462b4bc78db217525c9c05b04152d8e0438b3d88ae534a585c54708692b9e329956084ab0d6412a4ad982620df40d04aa386fa4e72546c68f0d2217523d6c3910f5929ce48c8ad894af0f9486741cd81d20732100c6110401294e2aa954884730dbc11c49f98ada2a8a403c21b100d031e30180c6932f0fcc86e498187e62f1a442c051110925fe1448a8c92fb123cab6490188a64e82075c0eb120125be018946a907f013441f496180ba257a4aec0552259256e0188a568e9b)) (q (ReplayFast.packedGroup 6 0xfc4802817502fe3c9418c8f9105ee3442b26c1d1057e0e841b0854d06ba152408081031da63a6c03f804d004a562408381171e0604840ba84a320093fe60e985ef1ff11ef639f86210f792f863a0873f07562f8238dc5a30e310c4e39f862306261c6a439c73f10e513a639f84e8ac971c747bc4f0b8e7e3c2a274c62109d21c42b24c7291f952d6e7ec871d1fb9011e0238361069e2d6a84ec7412139591e39f873d05b63642ae3c6a50f2d2d6e5ad95c704a5550e39f87110e261334178954328dd13b627687109ff31d0439f83ab1ff1591639e824b211d590e20b944a897312e437d56419f963eac805861d20d958fe39e87609daf1cfc76b563bac763eac1f98fe2a0af3e341f78f86897b12f437d4f9ba0ae3e6c395903ea0af1c9482b563d89ee1fa2b1dc3f507ee3e9ab1cc51d148d58de7fe96358e4a3e2ab19cfbf2c631c947c153e78a361fa2523ca3527ce298456281b5148d58be7ce8725208958b68339052ac5758ac1f683f31f4558ae7e383e91f4d414e8298f8cac4b58941f483ef1f5558967e583f51f45588e3978fca9a233dbc1b0835704e240641308f91073a3442adbc62105dd511e2a1835729ed346e1ce8d1aa2fb3d9c02a8fc6a177169438c509d8c3a1a72847c7250e463e32839c5b90e2141c630d869ca0db1d0439f81d3075217ec2ea506b84b21a72834c6030c0a3d8a833c72f0e463e6a82bc71d1f31414e392900e99c33e540868f8a907f40240868fe28f4b3dac4a78ece8d3717742ed8fb8832b1844109883f0d3624e205ac47b09021afc35e80b5032a42d22a7c21b00aa07fa0cac48108f602d435c86bf0d3e53ac3d28195217602d42a785d9213a41cc10d80570c0618c442f917d001e4f022a7c057231a153a66fccdf07d20fbc8424cdfa1020fd484941e18ad256da0cac7a529d6120423d80b50d721afc34f819520ae42eca75854f23c60784834454fa13a0fa484741e1a9d6088411e909d07d20fbc0f0906b129e097c2a787c283c3588c8574195890211ec05a844f0d3e337c11085df032a1814593863120a6218411e87b703c106562ef822120e241b411e8603032a078266fc47b0d3e337c838905320ce2c9c8f185dd2111337e34f85d919be41b48258b27809a2c9a66fd0570bb21a7c0279073164f086c12f81fe8f4b53ac240847b016a1ae435f869f2c4e589484e90690c0602d422782210bbe18c443087b703c208f485d41e199be2c9c67081e1288e24e41fe856506e200bc3d2841aac4b58941f7909cac4b42741f49625215d58a611e9062ac4f016c3c55625ac4a00ec84756258a3a0f148475623807614741e256218bee4e9ab0fc3e5082217841ea8001289507fe30281fea9ef06b41975453a9ee514c53c4fa985b63ea2100c2150401587610c927aac2b20fc2f187870f854d2e9a5931925aa0fc4992534bac2a4bbc1f2934aac2b0f341f59614ac37028c21c561982120482a37c61128dd21ae20b802d10d61efab0bd29d07ce4a3ab0ad2e307ce4c62b09c009254a451e1649146ac23151c29c84c09c6b33ec32d8e34ac131624a7f5395ac124e52471c0af11c5583e2b884c0ac1b016c106560b814a0942b04d37509424c02622c657188956de260853f0b4d55a62b781a0a74f15a428b93a690db56dc33d874110d91d1643e8ebe867b143c37285630e7212342be954b109a213c414888909521d243a2833d081e21029dad4a90dd64ed2782c5851e09384e2358e1284c71b1413149818436260274bc1271d2d34fe2ac8d3e924f15a449346df85761b7a1a6c35f004e19341a682529e9f0ddcab448579e9e215aa87c3812a1d432e1f290ca98db0504636438b87160e2468c560785ce28ec17255b5a4ca4384130911491a3163c4684a07868e0c62467c8cf2b69237e00b800d016d141e283850d140d071e09281c691a3237c48681c311a158162c0857d1841580e1cc8364815f005c00680ae97c318942ea443388662f82b00d20f09e5095612a83c4ab8b151c29c95c5099157fe2dc93faabfb0dfc3ad55f383a657ca744c37b049e3a2412955fb8af61d6aafcd16703224282096c4930259124615a8490827704ec9ce55f78a26323aafac3af0ba2171c38984fcabe7075c12755f18aae15546eb55ef8bea1a0aaf6c4e7087157ae56e846315b557a63268026838f125c0e342a9aae2416415450a3847a08ec85155e7893229f2af2d1e307861dc42fb82eaabc715ec9f08073124157862f585ef05cd577e2ac85551be546ee38591baabbb2a3c54f827d15952d962ad85570aaa2d9212ac04704a9576e284850f18290b4e1bd82d293db155c2aa89ecabb30acc0b555d78a12143c72b55d586fe19643ad4ed185663b42ae8c5bd2ba13b461ae82b51da1572626184c50df20f1aae2d1e305d537362898dccab87027c012412d856604b2ae0c5f522ed071e15981c6998b16e466255bda3c656f2248c6f1092156fe4a095bd89860b8c26055b986f60ba273ace75037a070c57a55b5921606dc46d48cf837a070c4675027829e409a73ad5b5172100f601e8e74936f56e44db8b4aab7306f40e18afeab6b06dc588559f8be60f0a5f0c5f317c1562601b8e74aaf70acc17654f3a9e60cd41958b8e974b2e245d2556d829e3b8aab0c0db0aa12cbe1b5836906da2cbaaaacac10dca2b22aa8c05d0f15) (q (ReplayFast.packedGroup 6 0x1b1435f8f951f2e21ac43f8e871eb6040cb134a978052323a548c7c52c9a3eba4b6ca91163625b438e824b152d25b64b68a90921b50e44864b438202537a58dc7c520422b3e38289612c8e58ba3e9c0430fa52a5eb23900c95231f14802824b204125b638296452c5d2586810871d2085092e39e824a921b1c7480648b98dc61fd23afc73f0e7a33943af47c598ba17bc1e6874106c21cfc2a183570a9200e48c08fd509121e5ca6f806f00b2589c13c89130c2a22e23cbc361069e24323afcef70df507a62d181e88913184c24441e98e7a07a2131c54d0a7610dc44e843483d31b1c3af40298f8a00e401481e91faa22f41318fcf0f2e5892486c10304a51e5e02d80591e323d8c02b8ec70a860d5c1ae806b02fe2d0c7c3426383d222f401c8fd506ae00a402b854300b206c402d82631f5e2a4478a426386ae0d8413783e907ce3b4c7b7900504be05fc13141e9805201ac3e281e9121a58ac4b083570052015c02d854300b206c439f834f0a761cf41ae879702fe05ec2f782e9276e58e437d490d8052016c0f483b10bf641b4035896d159e139c02b8059152e2432567cf6707d63dac0bf8ef4921b0d5c1b0826f0a8606c41ae8eb31d960fac1f68ecf0f2e05fc0a385190c260c544864a9792da00a40f4906d00d60ec41ab836100ae016c137854300b20d7412f8b1b1e3a2a5c2238fef0c261e5c5a18ace952f2a5c628829b1a3d2c6e22180f3152d25b63e2802903d241b4035835706c2015c02d826f1f8e3b1c7b1896d04be3f3c0798a970c2611147eb4a9186ae0d841378f5f1d86097c10d8b1a83d30d5c01480570a8601640d8805b003a1f143a083610e7e0d740e9806b03d23b1c7b18f1912da3f3c2f785d504de185412f831f1fba0be46898a91017e2eca4b6c02900b21f1478c805b1ec6015c763806b0a860d5c1ae8b431f0e05fc4b64b4383620c8410e82f3062a29bc52fcb8f017e31aa0f4c02906ae016402d835d03d20fbc1f48acf06420c5477a8b43069e0d747908a5f1e293bd61a7835d1ed63d7c52fc17b14bd2d0e179821d18e12b3e1a7835d12da05fc0bd8f8314bf52f4174496d8f8a14ec2a4962520ae139ca1c8a5e83d300a4035835700ae150c02c805b0f8a0d842a4826f03d21e5c30a8613117313f445c835706ba0c7c2a181b1121a3c347968f111d66097c223821918a124364b68eb91d7a2434770496d92da3d6c7be8f7709b20bdc1328d1492db2b3c7cb9039121b086426c8c6c91730d5c2a181b10a761fbc0bf8aa30c761b1c2d38a468f2f0d5c1b0826f0a8606c47698f250877069452842639e4a3dbc1ab835d11723e420f4c35706c200a402b805b04de01ac00e87410e7e074c2ea81e92a4d00a601c87c506c20d3c0378029075216fc2e381ef03e2246421d895f04a6098cb12896d200a3f3c1f38fae84c701bc1d485c7087604044af834f06ba05d40bd817f2c9e098ca5a90210f2e0fa47c38e8f1df20894ae747978a860d5c9d483a91d863e0c78a81a5073a243221dc34f06ba2584b15964f296a0aa67e78faf07ca3f9a014c03900de0d842a6834f06ba00a409082a90876594c45e42a98a9a0d8401c806f0052048400f87c5069e0d740e9896102f605fc1548acd1e4e07aa154c0390f8a15341b0806f005204844b0817f02f605d4b1580e70e821cfc1a783570a761cf41ae81d300fe10dc067963b05523b8c7b88f1f046e094c2ea867b0d3e1e5c5a183e51ec63e1c78c82191dbf0bcc1ce8c6896870d3c29d939d1d163d7c77a8f831e2a06441ce82f316851e5e7f38f8b1ece45f430982190f2e3fba090c95f020201fa014c03900de1f143a083610a9a1cfc1a7854306ae14ec1ae854903a6009408396330876257c080963b057e562408b8173029e3dc478f8f3f04a617545c9810d2c4a00a47e5900511e23eac7678f8d1ed6184c932802d00e208640e88ede805300a47b18e8f1d8e3e8c77c81d1009a0e84251812080530f9c7458ec31ebe3bd47c18029295701c40e8825f04323b7a21dc03900de1f141b0854d069e14ec4b0894123c60294a55843b0c761934b2096551f8e0fbc7f3565587ee0fac7e756419f9640141f6883e92c32584b208fcb07ca3f8ab20c3f107ce3f1a4b0cfa31f4e0fac7d547c580720174aa883ab06c215340e987c512c2040403f80252c76071c3f4563b86c20d3c0f581f10bea094ab19c17502f6045a3e2c7c52ca25904b1d817f294258cab20c7c52ca255447fc83ab079a1d041b0854d06c60d3c2a183570a760d742a481d3128217ec45e906d09f6478c5f0912d0c3a04e4a5593dd2ca61314a1c934907ee1accb208f6b0436098462c5653a97a593ab28d5511ff20d841a7835703a63ebc4a085fb117a41b427d91e312322f8430e8139014a52ac7b790191e063a6c138825304c204347f386ab03222cdab26c7250e3a3e0cb238fb89a2340e438e9034808f011c4a047c580ba3444b2683f507e6074c39f87410756175430e85fd17c20d842a6835d0a9200e4aa881ef046e59440ba817b02fe045c0128acd00fe04043f48f671e3a3bf47c584cd04361f12b28c0e71fc6402c0808ecf1ed61aa410d804d0f2d593e0bd89e4ac9b01740ef4d1180ba077c7fc805d007255441d587410a9a1cfc1b1854306ae14ec1ae81d317c244b42ea81f11ede407c30e964d1fce) (ReplayFast.packedGroup 6 0x1b147ef43d5ab8208dc44e8e8f005a31747e780290d720f4c20588ed0ff21e1c2f18b431d8d014e014854306ae55440808868800b000c7e38ff91fce00140018fc71ff23f9c1d587410a9a0d8c2a1853b03a617e489696472c6d01263a0873d2bdd00167fb871d0e523ff42748fe28007000c3458a97000a3f9c0248ff7044a086c7c58f670fe25192024c22528723e2a002c68b0006098c2f787990bde000c0248a970d16098c014874106c21cfc1ab853b0a92074c7f580051fde182431f80530baa185430c8ffd1ece0f547498fdb04e2098410c8f8b0c1a50e43f78ecb1fee3bf4264844718790f560e885e107461f143fa88010eda1c1ca374053802a0974001868b1fd600147f7863f0c1201242f08a9704c60e8c0148361069e14ec39e854904a6014c7c587ef1f523bf42648ff7094e256c50888991171014e2f7801503e200741b0835704323d9c306827512b10016001868b000a1aec80040058e8251da001c049152e1a2c13180290e821cfc0e9800500a617bc30985d5002a09740f884790d2600541b0834f0a761a7c35d82530b6a104400183d51dcd16d635d903288f31d0439e86b50cf5014e02480530822104c23c9015113a3a6a23cc0050092014c208841308f216d444e86b71d5d16d6024805308222a5c112821b1f2a3dcc3f89439011a1c7481444798d16098c1e990150d1a11d2029c68b04c600a402983d308f240543588e0c88f31a2c131805307a600141b0834f08ea1a34040825300724f5c0f744758e820d841ab869301c6187c1374053800a00a434f805308ea227474d84790d1a39da23ac0530d3e012454b80290f92405474d80030d363b4a001c5e1009e110c07984752196208c41080030f3e1fdc400878d2c3e03242da827b0cb91f2600280530d3e2a5c014868d08f2193c1128ebd0fe250e4770871d1db91a3654b902f0d1a1a6e01f80570f911a3610d8e8288f3110c4868805104a03c423a430b8c3e1a72029c05300921a7c3458263005203e4367830b15a61fe441284790b1e1c62185c08106c20d3c1299015047e33ca029c0050d6e1a2c13185f5000a014c7bf8a970052086c10c8f9128721f4c80e89611e060c2c80f464f9da6086c75c40538e7e40bc55689e908863b9a002ca97000a014c32790250d1a4064112821b1f2e3ddca1c87f11a211a36360903a8c9f1a2c024826300521044707460d807214ec1eac0fd276e5202029c0050d16012413183d3204a10443588e40800b1a2c131804900a61104002802907aa0f4c472901487a71d0439e90b8800b1a2c131804900a6110401487410e7e1cf40e9869f07a617d4341800513be1982002c0490882227434582630e821cf42fa8683046e001454b860d0826089410d8e871d0650e43118ea70e3a3aaa306c4410d16098c0148e08800b3a6c07c800487a71a2c13180490d96014e22087410e7e074c2f78053140a1752029c5ef08821d0439e861900a619ec1ea836106ae09c41e943d588221a8c71843d39ee61aac1308d4080a71864014836106ae3824208841300a63dcc13882611a59014e44e869a80931a2c13187410e7a200c7d785ef00923ecc33d86c11f8501264018faf0d163e9c3a080490d3e1a8ca3b8fb680931a2c7d3864f1f6e11043278fb70c121a2c1e988031f5e3e9c13180291c12183420a88711d162024039940507aa3d7c02480530c3232dc78a80fd02aa0372327c3d30c9a200c7d785ef0e820d8439f834f03a6184c2ea801503de094c4018faf0bde074c39f87410c26175400a81f103de1a2c13183610a7603f49db8e888c1b200c7d785ef0d16098c01481d31c1218342fe86130c323edc7af863f29f518363a0873f0e7a17544898a0113fa193c7e186bb1f6e1824346825904c225647af43d390063ebc3458fa700523b0c22183d30f9e20121e9c04f0e7e0f541e985fd0c1a13343888fbe8f9f1d043e789471f6e184c34986bb1f85200e54b822504363e0c7af805b21a6200a486c04f0886555a401d64d1f7d1fee80a889501191e663a0873d0f3219ea3e2c02d2c851e6636090008d371b04757468b8d1613fc3af868b09fe1f1429d854909821a6c7d7901d0f321cb47c847998942179427f83cd0052150c39e854902f23c0c4b787fb0f3205cc27a8f2509a254b43738e548d371a2c01486030d3624347dc880321ae3cbc0b9890d17661a2a401c02910061fdc4b78f0702f22ece3978f98921b1ca434546e39e7e2e4a345c68b0dc624345d9872b1f192ece48686e30d161c6c3958f9c921b1f1458d90048dc72c6c5d9468b96362432185cfaf0bca25b47b780550c2207441d1853b0e7a152408c84a712b613243fa869910020c2ca3794050c36133480c871505e2080c34586e31cc525b639f86232b950c2e39f87110e261334185946f1edd243648687c5079a00a439f85430a7615248028fab201e180cb2384c1201a25b46898eff0fa616e438894850e25344e1e6873f0a92150c4458f6b00aa256c25387f50d322004a02946f099a53a438a900b05e2080c3448e6092db40147d5802928721fc48068f6b12da05e477f496d8d3e129c10d955a921b2c6c4b687c5121a40124b6c7c512da423c8024bb3a01a1d7e2fc875e92db25b43e2871b20412c6e0148acf8a860d5c548c17529ed25b6548896d0f8a1c9456785dd0052)))) (q (q (ReplayFast.packedGroup 6 0xc22155c05b21e60e7415591a3172e1e6a155d20f0e4a4bb2108c0710072097c4a788830f8606943e891a3116a05cc97392832ac60e7489240c78072074c10892d712860aac02b80fd210a0cbc0d180cd07ba321c01291a30882041c974902f24962214941943902f24bac8f785db1626031cab281ea8557084496b8bd721e508460819085020243cc86192e900e2180c07390f3065e068c441924b0c3e016c76481550421031e11b80e725ae031c359885f10c620043e8890d055643cc07e9085073a4a0c4a1817914e647bc5894469891e3beca7f43d58a16144460a43d38c5e18ac5cf43bb89865454262436388d2117c704430989b22e6a16dd2950e4e4cb2153d1e3014a250213cc46308da11647184263a35a069487f41c9a21606948d941b18ad21692075ce751369014e10f92a0808f444c03892ff2372012c06287930f6607240e58191073a45b40bc92aa8053444c854956500da00a4a8781eb243a087c955817902e645b44b491b880530d2c1158199289205e490e821f255500160028cab0c56322a002c62d0c5e3892001c0330775000658d8003000a3f8c000906d117a011c7c582db1fee1ca438f8028808f1c9c39780299ffa18547f34005808e0002001c001117a0d3c1ae8263000652f425d89e4800706c4000906d000a09e431181ff0052000413c906d089e186c0d8862912823284001912f01d5000e000906d04f2186c31081b10c52000c22782a707a6014c36642a79fa611048124053889e014a13cc1b1000a419c0d89053000b098c00085fb0a761524a1c800484c7139c00041ff843608947ad41b18362000c000906d117a2504014835706ba478c27381ff04c63f4c7e78f870ce6184c30a86191fae3f7418b8f630d560bd46d7426382720d3c2a1835d0a920ba4a5e82630c2a18ec27986730ff63e54393900884c73e4480282631ede188c393901e84c70864153917f203e186c80c41ff8002139c8f185fb0a9250e43e9817f07bd06c600083b12ca103ae3598c8c800707fc00089410c9a0d841a7825320da00a413180030c3e1a6c23a869f01d63b1c7e78f630bb22c9a075c003000225043268361069e094c34d84750d3e41b430d861f03fe17f401480eb08863ae47708ed30c9e01542ec863110de217c7598699100205d4a6d87a481d700a470b4003800225043268361069e094c0ff844f00061b2c0d8869b01d600a470a41b1800225043268361069e094c13181b11fad098e00089412aa202948f141b18c9a00044a08361069e094c000894123c60294aa881b083ff00044a0864d06c20d3c129906d00523fe4309876f014a537c70b85b501d7110c2208eda80a7150c29d90ba809358bc81040058fa61312001c6ad0d464062000c005089e098c001802906c20d3c0e980010bde3fe47d1803923023f5402480531fa6094c20880eb1fae382430681fe81d71d0439f86130baa27c435d8fde80a7000c7fc8005089e098c1e986c11fbd012600180011ff2001422782630d3e1ac41e98fd28003000400280031f463f3c0248fd3082200e4227826300520d3c29d81d300a63a3c0758f63043626044a28ec700ae0f520ffc4451d8d03ae00180051f463f3c0248fd30822113c13180eb1f0e089424440eb800613a2029c6ad0bba21ac07580531fae40bc763404980063e8c002844f04c600a444e83d300923a3c34f8237005a104c56987f90fee1e1c43085e31d8e014c8178fd7242208942748f8680a73d8c8348278800300040ff805284f3086c4cb41ff96360eac002844f04c61cfc0e9875f03fe1ca43919029207e0f4c02486210cc107fe1d587410a9a0d8c2a1853b03a6402480685f50e3a44b4807405380020eac002844f04c600a43a083610e7e0d5c0e990151f5e22742fa8e9b17c217542098f6f0c3a406413882611a5500060148053000240642a1835703fd0006014854306ae00047db81ffa06221a2000c35706ba000426581ff294205d40bf831883ff074c0008be10bf2001420881ff206a40bc0e98be10bf23b748068005089e098c2a183570a7616949d48593192a300411281a51f320c2479741ff83a600045f085f90a9214ec26080050822113c131805d03fe129c2508eff02f209e47c68489873a31d20ffc62519264fec0ff872904f308947c641ff8a86152418488e08003001420886ad0c9a0eac227826300521d0439f81d304f218742ea85f900023de40ff87291ed507fe7bc853b0a9205ec77784c913b1000610d86050c3a1ab42ec87410c6221843fb8d61000241ac0ff42799eee1b2c10d8c968197096484e4053800a1a8c343864d089e098c01481d30072014c36592210bb20174351868707560d841a783570a7609e41ea82751d86032c5938f5e87ab03f40399481004a048c9ce42798c9a0d841a782531d16105411f8cee80a70014351864d1f5e10443438005089e098c01486cb1c190016001800507aa193413c848900a63f3a244c5ef1ff2460424487970b6b06c47eb4279800a000c13c80531f0e2c6cb11427980a6591c0018fd9163659220d8c0390d0e00a41b0854306ae589c9e0806f1ec63b1c13c805904ce34b454a81b1017e2eda1eac00300a63e8c7e98c5d1f9e0f54112821b1f0e3d8c274c7f128722d6a1eac89d1d1e00b462e8fcf07aa3f5c014921110c21fdc476840b07a6) (q (ReplayFast.packedGroup 6 0xeac84f841121090eae20a841725ad0ea69a190ab08264b9a0c9c9b71802064c5b3439f873e06dc0de8b24873f2bdc0e18ba885470ce40a440158b8e17443b58187075e0eac00a851b0ade563ca3f87110752529c2c582a30d6a4efc1cf903e8753275449981b907560cbc3b583af2b1e51fc00a83a9119a285c4d283ad0dd227dc3cc87948757275451581bd12660eac50f876b075e1e1c2808a168f0f1dac1d787cf075a27b43c387910b2a213c44488290ed60ebc4ea8a170f8a12346e49585134a04643748a528f9f27540e288cc8ed71dac515801509fe147428d89d511ee285c0da8933294e0a8c4d686b514660cac9d7476b8ed6275221ed5392b090eb61d6843c8c6f0354ad645bf905620521d7c8e90b7e17440ce8637075d1f2626c90448f8b285c2188a328f870de40cb47b98142093212bc257043e0884109923e8f6b15643d9c8470a1252c23d8c17f02e613e234dc3610d351e96984936307ca4cf23cfc17f0bb91e6e000824c8f3327dc4f1845114091e5e1ce92a88f2b0ecc23644bd897a0b923c9d2a125020fa4948479193ee114c50247878afe2812302d231043647721d7c3a9075e04cc302476b838623da3afc0d50b6917762ee875f271a1c8495d475f8e3a1cac96245dda5864e6c392938a873f0e7c2ee46b5935a1c2c50f469b8002093a34cc36d15cd10f605193e108791a3640b885288930f3c22440538442014a324c5950c92213a33ec66f2a8d19760008ac287570eac2c6815702d257d2327c5610c8b1ba49de425b855e096a1d6c3ad075215e423f80a3086d173622a94d2887b17342df83ad075215e4051843d12a219f231bc3850df918361c281a08c0b15d426445fb8af2560a2f1c2f9253517861bf82e8873f1b941cf44e988a6108a1cfc6e713350a8e2b6873d075a0ebc0c482a280970abc7e240298442084c931401d8b1213d200ac9e3073e00a42748015073e00741cf8015009600a41d583af09ea05b432e8511137d012e2c4801d8bc2270200ac5e300960eac1d4839f0ffe0ea41d592cb1f46171c2df801d002a17ec8f88ac32492086c49f45fb844224fa234c3530499012e1d5802907ea3f3c1d487ff0b8e16fc00e801500964a54234821f0432480c56192568a0f04cca224469873e24fa025c02907ea11a400e8015009601ba274c513138d012e1d581010206012a234c0290756178c30283e707ea0fc4987439f80520e7c28380290c6e0fbc1cf860d07560ea42fd87ff1f5e13a4234839d0c8917ee2fd860c8c6f0ea41cf83ab0c1a3e7c7d1863709d20e7493f8469805205cc0bc864f0a2614442344637873e00a4283c5e30c0912ee1ce927e873f007400a806f073a00a41f883f507ce171c2df83ab073e18e4987439f8206040401483f507ce18341d584bb0a0e012e88083ab212a01c401685bf073e00540b98179235e457c3c8804b021206444b4879524061dac0f89565112d12ee1fa83e70b8e16fc1d584bb2529183630680290d321a34283c01d02f200540b9806f0052171c2df83ab075218dca5a81470902131c27c85068d330ea434c468d873a1a3234cc69907ce0fbc97c469987560ea496a83f5265d1a361d583a92c2d1a2e2c5856f0b4d19761d483af17e5193e285802888d30eac1d48a0b08d22862322c3a90c8a0f9c1f792848c8b0eac1d4929507ea49fa306c3ab07524d2a302c3ab0752181496583f7258d18161f783eb25b117ee2e385bf09750b6611e89388547162c2a84263872e56aa063c535273900a62e385bf0c7200a2023c21924b900a60148001002a007403785c70b7e0eac1d487ff1586011c13192e52496086c0634263802a007403783a9008e17ec080895f005200042df85c707561ffc56181ef03e2246415f80e7073e0fa493190a92226074402a861104c60864955817328720b648dc936b22da129cb0c4263a22601c446a88830322065697f816d22d9011e00a8029000200742df85c707520eac3ff8ac300de07bc0f8891901ce4b2498d925507e6086c302930d11aa257c080909321fe0644038915d110605b413140298b8e16fc1d58029008e18e498d4047875600a490083a9259200cc00a801d00de039c2e383f3261a257c080909321fe08ec64480710f6a1ee434c8787129e022c92a81912a0608348ae82f104b205b400391ac8053171c2df8639002a007403780e70b8e0eac1d485fb12be0404014804707d2337c8fa90f3005601c411d8c890f6a1ee434c8787129e022c92591ef2a0608340b682f104b2001c8d140478b8e00741d492e5243a42a4889803300e208ec3d881950f72498c3c387d12a06083404595ad04b20a8c47d4029802a007403783a90bf604044af80e70b8e183490e90a90426087c93192ab2a0608340b995ad04b200a446880468c6708ec855460d87d208848fa45fb8bf64b5c1f493408bf70fb41f292e48bc7171c2df86388bc30f3c4dc45dd94221ba44d045078a0e28642818a0a8bb753441ec45d9879e37ea2dac397275113a61d683af0b3616842a844bb8d8e18ca244c5672a6225ea23ac397035911b696f85a326110ef625383bc860b0c143f543098c82191413a42ab8b72170c33f421185ea09840fe40c78c06039c06383ed25ae040c080908521e60844925830905564a0a184c05b21e60f340b987f123462e5c97684f9034a) (ReplayFast.packedGroup 6 0x12f42769069097200042a68f450e3a00ba2a6c0030e360c32276c34f0d36073c362824b2c49052e41f9624805f15341a785430a761524b12900d007617dc51d831302964e7477f840b11e200bcb0a80f503223b3c0808a38897b3d8c1f783e91ed63d7c1eb964a89730004110821b1e6d0486090830c85b3016c1b083570dc504860b9812102fe0b641524121802a05e402d81d506c215341ae8549007646340b98121208d0b6616c962487af1cfc39e85f709710aa6b1582a8861b0c3400143138a761524ac3430d8a8614ec0bf90ba85df3d9c1fb8f6a85b3150c2a487f109ee53c2152c54306ae05cca7b42118002084416c8f4c842308f411d8e9e839f00041b0834f049a486434d4033802a000c000874106c21cfc1a7854306ae00cc0ea861923fe175431d88e7296a17b435d86c7049e0844a7b853b0a9a10d40e78fa71f6652e415284151d15073e00a853b0a9a10d439f874103aa17542eb896d05de3fac7fb8ffd0da23fbc0008009039e0e8431f86070eda21943df94b91d250bbe1f2830d05de3f4a186c411054b00041a7853b0a9205e4a5c84c903420a9411e82d9847e39fa152c00106ba0d3c176873d165233ac678945f1985084601980030c760d8435d835704ea080602d8958806709a401941fd8d8e18ea024c53b0a9a10d41ae8357063e01247b38f731ebe08f42088cf28093084c0fe804900a20be47fe808d207203ec11e95c68093084c79680491e5107f66248c3304c207f2019c17f0065078e000836106ae09c47a880091e6e11041308d448067000c01981e3019507967238d550d1239a20f1c5490a8613cc0008361069e0d5c31d86bb0d821b1c138824f03c63d9c7b58f7d1eee0fac22084cf1c21078e0f181e503fa09846268c51079e31520fec0011ea208f481241e58002084c13d8f4500123d5426783eb1a5d078e00081e304263d147a88f55099e098465c41e3987630dc1e78c3e81973d8c0008f4106c20d3c1ab863b0d761b0410982711fae093c7e9804984c208f4617403380020d842a6834f0a8614ec2a486151dae079418684f503d200cc7a08f631f8e239ca808435049e3f4c7d18411047a084c61c403383d207942668ed7061a0bc430a94470092032c308805528421f043e387b710120f640f488e70c76540435d803303c60f9416c8fea83c73e9c2208fb681973d9c1f28e0b1ebd01260f495010066084c7b383e51ebd00ce000800907ca3cf2001c0011eae00cc7ef80cb204207f43c88f0904023f0c2f3804920220f9c4b787f51002000c7bf805528de536c26681e52089000e00180331fbe032c81081fd009240443c88f0904023f0c1f384a30a9214ec26191ff03c61fc479987c91c3108060fe80cb204200047ab95010c32084c7bf41fd991e032c81080331fbe150c2a481fd040240441f590010ede382c31d95f708f613cc2858e668403032c81080331fbe323c0fe85ed0a8615240a3904502ea3ccc27e84d9195107f60008f5706c20d3c7e183e5200231741279033047a311a0f2c73f0c2a1c420f1c5430a9247fc4b684fc8197012480880cb000625b47bf80331fbe078c81d804920220fbc0008f570bbe21fa0f1c0331fbe0124808873f0a8615240f18f7f11160124065901083c7032c0008f57042e0fbc3ca403380664044024c17f000500ce9c090450a860d5c1ae854909fe00cc7e180491e6613dc26994f11efe0c7c17c8dab07ea2a1c8104049a702411439183d7204100ce9c080330c2e0122065c72320890126024904480674e04822803300931c8c81040338e821cfc2f689132821000e7ce80cb0006078c01980011eae087c1a7853b0e7a0d742a4804920860b9c0f2951902f6319c264945c83cb1cfc1ab835d062e0c5430a84ec8093000439f834f0e7a0d7402441e380023d5c39f873d057e0b147da90428067000c0658001069e1cfc39e835d006601262f584bd1f6900ce76b90451f3a1c8482140039f3a032c00180011eae1cf415f82c50586410c8e68f0880074084065804929423f7c30180011eae177c7ce821f0e7a078ca5e8fc300660fa40f287bb0f6e50644308003289618c4433849d08161a7c152903283c740847ce872b2085032e0658f7f298e1cfc2a1854903c6222c27941e3a0223f7c0f194471f3a0c4c10841e3802a07543a0873f07de0f9c8108fc30c3217b42ea40cba02200047ab8f9d043e032c79981fd1fbe216c10087c10f6e078a0fec35706ba07d418a8f0b1e6607d480880011eae3e7410f85430a92411427b84d318d9032e8088f9d01960f8c10840cb9f3a404406587c10f6e07d40008f57043e0d5c1b08fdf0c1607f481d827104c2346c0f1c0011eae0fac1f783e7200240847e18a85021a3abc0f190328c1740447ce82118e4e41120fec0011eae087c30d95430c360fac1f783e7200240846638fc2819700047ab821f0e82032c7ef805512ba182ca3a8259207641c482240cb80023d5c10f83e3208a183c17a821103fa032c81d47958c36550a3c8c0011eae05e410f8f9c8f0f00541c9822b0562485c746818d069a3e3c0128a3d1fc91dae1ac834b05c90e7e1cf95d3165606d45d646b5a7be00222e8c015012a570a2e3c015013653721d7c0150bea2ab21d6c015126d0d8e70f85051c3509e613c83631c190eae205846308a60d8c70a43a98752))) (q (ReplayFast.packedGroup 6 0x24bc46489ab0e16208450988098ad2249c28e88089043157c37285050e892026ac89482900706c42b493f69003156475f47f783aa075c1cb87f68c1b15ec30647ff8ffe25344bc829713111ffe3ff8955051625aa3ffc27d050227223fdc26504c2438a3fcc22928a11ef60e981d504ae17242e086348f6f1ef437387b68fef0354137460583aa074c30247f583aa074c914821324d91fbe8f4823b20f51fae46795bb11d51f8e2c5801b0042564c0d6839701bd1f4e2b594c08fa3173c2e080ad070219ecaf947cf8026008c2b4856f027d1f160c285870f891f263e481b50372226a3e4c8db036622aa3e2c3fd10151f060c3873d070a4f323dfc5c90036504427c47bd933e1ba450647bb868e0c523dbc6e51331113622a844c8d37021c0428b3086c300041b0869b049a1e6635b835c8f2b005c00680b087230514193870b07224ec2333c017001a199a3c8c139274d1db6158833905d11c6e1e7941c8e33106c29684aa8deb0e5ca7346e3872e03540d44015872e0052368c5110766157425946678b160f7406881aa8cc352a49f5954a8cb317ac9f8463f8aba10362068840875f08ac9ff826f27960ebc12646318b16199a00ac58b29ce00540d6460f86fe1d5a305c24504920d92303d3a90bbf0d1c0cf45d79282570421c45d58ada162c1c2939d231656cca7381ad00e600522d7c0632825153621c893500111526246857d09b914ee2b5847d0b5114960a781590ba110ce0208433079613b62fb875a821f190c03b8408802b0054087413b802a04ea25ec0152ba912e600a8e9c8887005469d403d802a00f20afc01502bd0f7600a83dc87c7005495843d7802a39e21aec01510ad0d5e00a8aac869f00543f14319802a198218bc0151519059e00a8166826f005409b4313802a1bd2185c0150cb10bbe00a940085b3005456642c7802a29ca152c0152829084600a947a83ff00542924067802a50ea028c0150ba9009600a8024806700cc88a8443263d00ce220844521fd00be08093c08007000c017803300a207fc108871b054a019c152835706ba0c543de82c707ae0b647fe83f31f7d0b6616c83f32c690b661eb9630858f0a941ab835d062a1ef47cd42a586ba18a415494bd0e7e0d5c0ba8719062a3e6c38987150b72509ca2b41ff83fe0846567805083ff07fc001803300a21c6c31494c7055258fc38c803b04221d0418541ff800600bc02880330a860d5c38d8a910c52531c154803b2c7e1c640ff826d04231b2c28e87ec83ff1c641ab835d05b205d418c851b10e507a624681cf8abe4ed20a5c03b0789032e82c8319041501460288033005e032c39f85430a92222cb1640cba98e0146017803300060b1c0a5805102da01640ff81cf03d20e7406541e980020d741a782e506ae14ec39e854918d2317c18b81e30549073e1a7800106ba00bc1728033039e07a462f41cf8656032e7c683f707ea032c7c5803b231a11fc189405186ae07fc1b0854306ba0c540d683e305de3e347ad8f1120ae0fdc1fa805100ba3e2c7c1895f0d7e1b1425c81cf19c208441388f972996571a177c39d09720bbc1798f2107ee3c7225cc00106c20d3c1ab86bf0d8a09c41279527186a040c10843e38a8614ec6348b8f037a06e46378a6f090216920a5c357005e00cc0ff8543029600bc000834f06ba0b9463081e983d20a92186d38109e90b1eb1f800283d31cfc29d873d0a921bf434285f70985078e3429495098501269e0800a8067000c019804902ea0b1a065c39d1f05012600182c70e7a000c3b185af000658fc13480cb0c2a186402440cb800600bc1ab963f04d21cf439f876306ba032c18c851b0e21032e76b8ec900930d841ab86bb04e21b040f48001069e093c065804903c50b1e2a1853b0e7a1d8438c86c70b490a9600082a51e723d4c1638eea854b518416282c91de1048630c8ec8806700bc00180011e923e4410f854306ae04847d78033054a3184161814b1e050a960908faf006600041a7854306ae0d74172814b82da53da090c0011e923e4410f834f06ba052cb038120829700047a482c50586407451d8f02806700cc7e783b107ce0aa438d9004806700047a48f91043e0d5c1ae814b00660b0c781816d1e4a531c7b783151dbd052e0008f491f22087c1a7835706ba0b940b68f25298e3dbc7718ede806700047a48f91043e1cfc1ab835d298e00cc7b78f9106ae0d7480f8317114904860008f49039e30c411e823b029500ce1f18621062a1c4a017c033061a00bc0908fcf0a860d5c1528057020205fca0d9005065e0f9c8c68fae854b3b4c15281031d3600047a4817302f23c944b48f02854b0a947698fcf0a860d5c2a4817302fe506c79288ad20090a960778ed2849705cc0bf84f682973a6c90c9014805f00bc090c5430a924e040b9817f2c7900be001830d005e0a9409084b909da15341f7824b089e1c6c1b0835704e20fbc25c8f6b029612f4805424b8e7e150c2a486bf0496403c9e994852a45153639f85430a923f742a686bf27a6548c12594848a9b15347b1836106ae09c47eb84bd84c230ba017c003061a0a94276812106c20d5c25e802f0a9a175c35f82711fae098465f45d784961c8c7e5454d80023d0439e823d04763f4c74786c51eb900be186844f07de00bc0bf814b80023d1411e814a805f0fbc001830d0242) (q (ReplayFast.packedGroup 6 0x4c0124303860607ba3e4d5090ead1f062b585a50a82245405188af0fa5072628584cd0f921f3c0e48e33180e0f3c0dc81b515ba2da469893b719e6360c03687e903d6326c0ee92008393142c26681c918260f3c22887e92619072628587cf037207243e08ae31a6233d41478ca0839313340e447cf899a2fc46ef8deb039311441e7930d2abe16bc0e447c98a16154c2b785690f922d647038ddf0f9e37d23e4c50b0fa22e1c5b48b7506da1b943e494628fa3142c0da8c2d180e306c3e7d4370dca1f261d9848d28b51f066098b6f036a37aa3dfcabd148206d452c4013802627423dec19903360d1c29a81ac8027252c14780128aef15dc80346498ab2144c2bf84590c911ee632d808c8f6f15bcabf47598b16249c28e86c703611d563b089268e8f162c327c56d0902527a221c399088519061be84268c171564a5894a88c0b0ecc87d45e7872e162c754868a89ef123c28b84f68bbf250402184c68bab132cb0045d38aee1d6a2e7c6cd0c821b3a2e4c1e70971170602d80390bf21972063c0c7035916b615b95748a9f172c33f45498ac20474256441d8cb6107223cc5590dce21f44234429870a57ea1dec5eb0bd21d521dcc1ab035214d42ef43af917a10e21d5c51b02f6436c388405380a600221cdc393045609bc102873d07060e6c16c818b1fc10e6e1c1873d072608ac1a69431075d0d8648c950e86b714042a443038002182a13cc3ab04f10bf608e864e85bb062476242a980620ef2138c7c10ba909562f5949683b300041dc410f8852043a0ebc5ef1fa1075639e8eac83a71ce47a7416f87260c0a09dd59f04a902c61be813a80470d6c76840218926130a00dc2b7029e5242009c97100261f8c0b7401383b225c42e7801307020b74302801b0f7a1d6200dc8ab113616b40e188c08027075c0e9824d00420284af9864d0026262c4bc88a7037207144818985294e15bcac78977273a25d408c86e70735004e0eb81d3049a008405095f30c9a009c339869f0b9217040ea80130036008ca0183cb01621f3c1cb95ab279a09c49fd83611eae3dfc7e184790d720aa47ef85e70a9e4082058d5f30c9a19cc01081d703a609340509403016217042e9856f2b1e4e7437e87b7023228bc17e8393072e2424482890b07370e6c3a3888d0fb2208a17ed5f30c9a009c0098023279a0d8482140b183461efc7a5856f2b1e0e4c9ce87b7023202c44e581b9118902c605881b9119102c64d88991134e158c17e4021abe619cc0eb81d3049a004c01080b105ba18163fb87bd0fd5173e0ec89710fa21ee42e7860505b91ee63e881d503ae0d1c41282dc8c0b408c3e442dd91b225e40e185ad130907664b881d703a61fd430281d905ba27420b7c383107e05ba16ec28b05ba23bc2d681b502de062449441d983a6075c4b887f50c0a07644e882830f711f8e1c187e28f4b029475841d983a6075c4b887f50c0a07642e485c10026006c2e98ad70b5a12044e585ab0a36147437d93fb137626bc1e486e50f4907660ec87f593a20a2446447c98f9e1f242d6890a83b3075c0e9860503b21fac3fa8ad70f791fd63fa95f30b9e1934013816e8feb0e0c3b041d983121fd43b0816f83ae07640b786948feb074c0eb86050ff60e0c3fa47fb83a6075c30287e30feb1d8c3dec5ad13a11ee649e88d3038625223bcc7fb2252097c93b46958e7a4372302c3810f71173e2e785c103ae074c12687792be50b7651181c311dd05be4a585c90b8205bc31a81d50c0a084c110927282df0d1c0b785cf0b82174c3de86950af653d4213867f0eb60b7472d46958ffe1ef41a3816f0b9217042e9863510be1fdc1ca86950e261fd442d485f8ffe1ef41a383390b92170431a801b0ba6074c389885f0426086c917817302fe462490e82f92822134c27c89a890bf074c0ea85c900361fd48eb817f065e47541f7941123a11fd62e481d5003607640e9822124e205e40b9817f05da464c014874f2822134caf987f509f208f44b247ff8f7a0d1c0b785c90b8207540eb81d30c6a0cec3b38395072615b43ff824d2be61d3c34a885b02f2040c0bf89d111e6486419784c72afe00a40da83d48d2b173c2e4869503a6084c10d922b13a2098414e898890b7173c2e4869503aa074c8ec91d713a21aa4141898882df23244e8816f038a289a411c323055e4ee23f1c6712be51d66a1180e7038a568a0b7c0e7004215b4411838502de2b5c3ae8759124105be41180e70b9217040ea81d32b0a216c0b7863504ae252a0b7c16f0fc5216e4e881b9125d215e28d8eba90a71ae4139482393a206fc47947cf8f7e242c44f81c512451efe3df81bd037622aa3dfc9c3037223022d6c8230a3617242e985ad294e055c38987be8b5b23cc0da88230a360dac2e785c103aa004c0eb85d303a624ac429856710ae1204abf94270b5615ac2d6891b0df6243ca1b86e511221dfc42d86830d82217c0408191049a23e41bd89830f9e104c8ab485f83b2074c9d68197120a0464a95485b921e004c010885b11fa02dc32d8089216d216e0eb81d32746094448280812759215e49585890b9e170400985d30ec224a49c985a70a76246c37d85ad0cf6243c329939490a706d40df889e907f57a4af94825a03609c23e9c47d0fa5208e4798823036a529c497482390460cac4d5482391e606fc0da8a2f1436) (ReplayFast.packedGroup 6 0x22b4219835b095e221450a958502320e841d384ab105a205c9f080810742280c05c89f4895f07244338a090aba27ba1adc1c906b6154c29085271c6e4edc2578a2486b728c426e811907420e9c50a84ab104e207c439813103920d6c1d1c8b913390d6e0988123025e04641d1835b028223441dcc8d3077113760e483a7074620d45048a0f123a27ac2be887303321ef41c0814112c613749f49540906b072441a8a2513de249446788b51389233e0e483a1074e55940cc899d07021bac4b384a928b21d3245ac1c90136024405083dd12ce1b8c13e8986906b28c42be83a7074621ccab28199070222d441a84dd02821ef445c8906916b0e841d38829111212a437589952a82254a439c081014227d44b983a1074a21ca219c8ad119e10cc433c5550aae27aa219c8ad119e10cc45a8827119a0e841d39585023212ac0de8866916b233c2198585030a0e9c1d183a5103e210426e88d5116a06f44d948d5a7c2233245ac8b52b0a233245ac08102321fec45a830f11aa16fc50748d588a627fa45ac3a1074622d2467c4330b0a06140e483a1074e0e8c1d28a25141227bc9f09585061e15743fd81190956209c40f884109ba22d67d081a500c63b02219c585030a07241d083a7074a1ce445a93b72aca24642a980811082204446281bd12ce10cc4f748c587420e944ab8433136522d62c28185118a12be0e48a09095e2672456c1c90af222b448a80a3276e4f842fd937302460f2c4678925144a22d4504899d030a12ba467c119119e234451843cb833e0d1c46981a90c0e054c1e583dc91a70344066802491a30e9c48e81cf120d233e2be88c5119b06f44e648c5830a06f446248c9838a2732462c9bd095e264a460c39707ae06a245cc55f114922d60e4858313f512be39c83a1074e0e942af86eb095d22b60e48a291157274c0e288ca914f0344ad4468d8b2a1a3420d44338cb610821e5c5410ffd0c3e1c2857b08661834022830f079617cc21444fb80ba57fc27d489b88a6245a445c1c90a66271217fc1f705fd22160e48a288b7f0e841d383a50b7d2036285832e8ffb11f4a4145bf8aba115620d85bf09550fe62b5847b0b4907ee1d083a50ac654c4aa041c993a622d42b581fb0392278451688f508f606fc0da88cb12621d1ca41851d146222b450a41fb940607ec2b683f92afe226c14588cb131e098c22a43f98392278447a845b074e0e8c1d28a1d0a16160c1fc880d103a207c22584dd01760504ac9888a83f727840fd88ad146107ee34f87610392278451881fb272628520fdc73911ea280c50e81830ace142c45341c9839227d445c89e10ffa22b451895850232461c28883a11346280c37483f9110a07ea3feca1511722784315869f122a54ec28e8761124e4e4c3fe850b115522e64f088b9115a15bc0c781c9145a27d450a852308f61474a418454917322d445c8a2c917f1ba40fd48b991721d7451848b98cfa28c245ac1c913e922b628885329157247c0dc88be914f0e9c1d283f90b06210440647fd87420e8c9b793250ffa4bba1fcc3a1074618ac22d83f889ef162427b47c1a6e61f0244dc1c908fa27d244bc04110b121be001855088ab06e449841df8ee2338cab441c990de11540e48a2d0eba16ac0e48455145a1d74437889b09021a2c45341c9912e077c437845508162784516889b284e072450e489b926212040dc88ca913356dc27a489788aa28b42c581df10de06c424088cb03be06fc47a8a0314622d8ca01897283bf077c50a401587021e9c04b939d014e005243fc56d1131077e44b845503be226c44b887e83bf21bc20581de914f232c0df88f483bf0e841d192ef264a0f141e1800d03bd22961d083a72952227e375945a91371d745164897912e285244cc75d0b4d225e28889e090df11541d083a7074a13fc516889711ea147450a855d2b1e268c29986e9146212a43ae954727c220b4326808110dd225e28e8455145a06fc46584ff142a14cc5188747111706d449848859052203a43fc5331461115622a82a1052e232c698897290fb10642df84a888ab23d40da845490eb18ac1fc445590fa23d422a893104e20e5c43a445594620e841d286530ac60db4573888f102e115420c487d926206fc465939f10e91156232845513b921d6145898e90e7550432d8871911e21be40b842090d7162c2b785a890d319342144867937a54ec46e4865813202a402e802490c72104791486185e64952244c653091114ce1d083a70dca157ca2d84308a4723d44fa8915119512bea16853283f712bc29184b2805300a40fd46f18df21bc418b485f84560d2415b824f279600fc01245e185621782331c66300a1216e1c2857b242920fe5ea8ab103763682412c56d0eb51ffe2e38bf700fd1fee09185c68fef10acacf47f5870a578a3f5c23100fd1f8e0218fd48737040c01a8057069e5202009c0130735199e00986668a4b004c2924015802600523c3c0130f0d171e00985c68ba3004c2e840b1802602c225ec01309791f460098bc6807b004c01e415f8026057a1eec01307b90f8e00983e287af004c1eb41d58026075218cc01306310c5e009831682cf004c0b34137802604da189c01306250c2e009830a85df004c17742d980260b621a7c013069d0a9600982a48f9f004c43a41ff802607fa033c01300cd01460098050804b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a94357934e921f02fc6a1490da4120942485c6cd0b9e1a72484c2530bea0932483c025114601fa482c0bf1a89240e1b9837116ad23fe6cf8d9b0766366247ec537161504ee1e185f70275185e30b84f883ab15fc1fe8453089507260e481d49133055c2c6889929491a869aa86a126b923ee390936491f335fc5b0811d1c3923de92e82f3253d23d6129825100860842479c381273923c65c684288c8f191c03d840891df143c69048eda93a35d43728d6c91cf239c4be411f8a6e047a475cacb15e610c457448e7aa2a3a42472c21100fd11be23784611c2d238645e847709812376237846108d6382246dc01f092e4af246cc15d054523160ad88c49147025c45148d782b6017427a48d5856e1a52468c5590aae390a467c46108d63752466c5550aae2ffa465c6eb17fd232619694e0918f118ca1e48c582a20092461c15102460602454c57f08a6552a0b3c57f08a6182a0b0c16102ce22a445dc1bd14cd22a60b38aca89fb114c55f416782c206ec0e28bf082c3163445b838102c20e5c11593a9035a035c0b380a7274206620b0c8372b560d4445b838102c2071445488c7115205a4ad5835303f6163427e48a9906e05a446444fd8b1e22a4461876309f922a63b388bb09fb1a146bb8da7293a501a0b0d5ab06a222dc41a883702ae07ec056838102d216342c788a9118a0cec0b08dc9276e04c4ab287630a6e025c012848500c613f479582ed113a2bec36748c5ab560d4441b88b70702231c454883702d255c445b858f2b560d4c0ab81fb0b1a23144618762918b22ec34288c4915320dc0b49571116e163c3b388a911930cec0b084e92ac922a6ad5835306a220dc0ab81fb070205a42c688a9118f04c4a6f82e4915302b41c088bb1152231655392c3239649ecb0e8ede918702b41c081890ce215ec9f0842910ee093c04b85f90812521a45dc1890af64f84aa3893b021e19dca4348b9a702530a45bc8b7038a07045ac48b79596153e0e18a4a85ab0b5415e84290b7a153a11ac01f022208d245ac7f5116705b4ac9417182e2564a3e3c5110dd21cda138c39704e11dde3bb87c6915b24ec21486b710b522ae2878cf69147029c01248858db2045424d48718cee1994028444d8d1211322efcaeb115637ec57588850bbe21c45758015114637ea455cd03052a37ea1ebc39704560e0441a80c711820f5c1ee8ee92751031e0a68123018d177e57585df1bf522a68f38fac914b14740d848a38372308244dc3471819222e1d9841a910b06fc5bd4873890e21aa438ce671bf607145754867918214fc09189da90bf363c3758e56906b0e04a2145b78eee16da416c62d06661cda40ac73f2861194608b8024802b15bc00a40b9817219423b9c0b90ee516de05c85b68eef02e43bb47bd8c561cd2346cce30ee252ca31ac3d71ec9177e1448d548b7f15fc72345918562235a299c62d059e0cccab34527872e1bd40d6814d07ad148e18c885e8963561409193e12b66230404c83dc895707ac9ad85de8867171ca2043a78bee0f0a05cc0b9110a070c4e941c98c864fb205cc1c9145202e447a41a1874218d205cc1a10a4e02e2054c099015200921d2c5c727c10e862f585e9085107ee0ce83472b5506860d080b903f6149c255852283f7164c2c885590e720e841d383a503f610cc4208811096110ce2c981fb030a149ca018433038a255a258c41b0102566cab28a15134625cc1c0954d07420e9c37594a928b212c2293c50f142910cea01819d2b36228c21988fe8a430674acd843386920d1c04d809108650f2e2fd80a30af24dcc09183ca89d301cc02b8035004913760e39565096b01ac2e343a3874620dc097812311a507ee32d81fa895f0e04a6a43a382ae56ac41b87bd06a20d1c068939d29ae171a05cc1c9017228a20d0d53b146102e605c88f5074628c425788f513a607140de88cb070a562c25a8911033a247444d81a0896b4f8404895b32b0a16340b381ab01a21fea257c0b914390e8e1d18a1c887b15fc27443a3910a0e8c498843d115512ae0e289d2887b16343af898f13a614cc50a948b04fa25ca1d1c1bd13a5058624b8161025212d20d0c55707420e940d093e3083506861d083a7102a20ac21e40b991ea221445680b903421374ac283a30afa0e841d38119026612bc4f584ab1052213c293859489bb22b405c83a30afa06841d083a508d6155c9f080810d190e8e0d088b3105a561408c813311764f8c2df41a189ba14841d181a10afa219c459882d07420e942ca8423109e20d445148678afa14841d083a5038a26cc23585950846213c4ab883590260e04abc841a83430e8c26e85210392230c4f781c9138a222c5048575034220d432d940312cd20d61d083a510e249820d0c1c90102021c0d0838112cd20b622988b68a4f11844f343a389ba04c409981c9074604cc09885270232148441688bb038a26f2416c57d07420e9c2558829109e22942ca846b1151149e4f588b913290e8e1d18a0889bb231c0e488c9144902e645681c9017254eca01819d2b360d241a3809b012210cc26e852113e6155c5124521839215642b189ee89bb02040e483a1074e0e9426e8a2513de24944b38739030a161432d88411022108226ec081074e0e942be84dd030a233439c81bd1082204446244dd90e624b2219ce9711a60d6e1ee81a88173) (ReplayFast.packedGroup 6 0x35da01ec0a7038216446d3858f1bd611a438a8dfb0e1600f43b38e0501c6278a01ec59108d237ec38a8deb12ca00f45ac823504cf11646e942359b4e1c2c284855b0306163c2ca884d109e207440989f11bea04e44f68ddf07fa08d47fd93650eea1d8c24584c91ee908d66d3870b0b1e374c1e7844903aa099c4f982350ec527ce93e91f3267d27c640f8509091a136c1e78dd288d3320c13d846919b927be2848dcc93db153c23f876326c9070605381c0867b1c2c55c41c19596070419e48f791ee46ca19ecb591b920df48c3819d1596381c6ef8df508d609fc19e8cdd02c2177a4f0c6e5162d25563448dea8aff15fc22c8954814f029c4f08d0e895f0cac4ea40a793c2029c0e18b41014209f466440a1895e254441a81230a7202824f5c0a50ce657b43d249e1814e27840e1803d167127a60e18b3893cf0f3c99249e5877e3c3a4f0c9e1014d278e344939893c300f40e189df85062c824eecd030e1633324dac27d166125a613e896888d30dec4da95ab013a079c23440d1814a0dec33980d0807b4edcab2809b012200f24ecc06d1369029e05381c5153d27563858820814f029c4e9c1c5155d274628485de8a9f0dfc37b8fa510a9029e0e2854f014e29a24e6c27d15111cce79894888a9f07142a740a78262559455180a7012e14d41ee8fb103550ebe23f80a50ce60ebc3d244df8dce1ccc43c887b103e222426f49cb8722220485949c98a4a26b42e849c78a321802328c47f28f1153603681790ca107b600481ed0a9927160a790129387157c431479d86921e724e0c349022d05ae008800d02d526965d689a5179d26fe6c492c28ccb032c18a407d8aa2199403e49bd845e1542068c25104a6079c1a9822d07ba06b40d4853f01a2262449449bb80da07c24dcd32d25ee36149a949b7995a39bc1438d58933b52643e349999c0226744cc49b5906e071c469403d87ba14dc29a81ad03560d4406888d3007a045a4cec99d133f01944cf4999933626624d9c519091e26824d8c61d282126be06795b08f770d243dd49ad856e049ca8f49ab8a22373a4d4c99b170126764ce8e00934f0a3c13e8c56934b07745ce497985fa2d244ca47bd8a161ef23eac33112f10c7e1b2826b063d00fe1c2857b0faa00fa4d1c3b32505164619c83950b21268644c8836933f35641418cac933b34241478cac933706d461349999702263e2bd8385273a4f8403587fa920f19a4380436184560d821dcc339131d019611580648143028446983b902a6241a4cbc12f0335260e3b3898290731c2c19681451e0a20e417f499586e23ffa191d3ad2a3a0bf2032c637072e0192165c323059526064c08e6e93270e7495f499180d600924c7c2b11ed9262e28f8180930f04744c34989824a04d401249878dd2208a4c2c57b276e54ec4c1d547205a24ea4c0c29d0516315a4bfccd701122d4a4bcc33518c925de17e951d27c9218e246886292eb160cacc488b8aba0ff4228888a8893160c1fe8451089125ce2b484c492e30b64128496f869608c464246ef8dde0c4a4b6c96d07b5125618993ec82530df455181290b8e067a0b2c4f509f212549e9816492db16bc30e48d584560e4c46a461d8c3a531c13944798e1611e24b5c23100491f366ce83cf1b31090e3e6824283e707cc54d496985162cb2264c5730c9a1d3c264950a90d31b84434890089930ec426448f19c6a397a3cdc4530679197e118890885bb0dec115879b05b90bbe1ac834b05d108d63628f7482bf1c2c63840b18e7a4f84ad980b10122057c371406581aa019437140b1a7c20244ac283850af6061c1ca88a70b8e0bbc05882350cbe23c22dfc57d0b7d259e32b8e0292cb15fc6f54909872651b2104c20904e504f61c98187070208ac05093cb1212205418c83171d3104ae09e812b12c7033c06980248a47000429149619a0e213a4aec6e7246920662ab88451032554a4adc50d0c15255e21e8c1292ab144c2ca49538cae2e0a4a6c6f9098d252e5799541151d19b63368c4e927f497c10c92a08d371a6c5258089151d233e9a28265221513f646784fc9243241449f4911808a2482483c211120d18360c5920c88670044219439b873652e2181c5f5060500c6018951683e7183407381f292071ac448845e586ce240a154c5e50551074e19881d28f0f0dec3c348dd870619c43ad45b791ba57aa13bc2771baa11646e3427788c609da1dbc37f06161d5a1dac3b7076a16da117c22d045e10224a4cbed050e2e424a3c25f248d251621893eb1151250e16c81048c1b1834692829919691836146827f19b113f627e8abc83e70a844bf82951979010e989934f07d24b7201fc1f3008600fc3064703965e240c38145238456148a49fca9f14ce030c571493d90924daa49cd26b0426489a49bd16322be1cac8a249338ae20efc2614925924a13e2498c211049924be16291468a47081429183ad06c91d4e392872b26c119963a986652579148e15c82070a4524b63748c188bd317a47e4492b8a6a5332494c359022e0842023c047253d18f62de863c924b12543894923845a01fa490d50514761d6a48fc03b006e130a48ec05900ba53fa33dc253121219ea2d6d4c727020c6a0b1c1630b59246e2ad855516e9243e05e890e920b246c05e89049237304c0608bc2922f16e46d4491392224d3435493569223)) (q (ReplayFast.packedGroup 6 0x72650481671aba00f41e58b871c9e37142ad82af0e1607243ef88c919650726426857f1c59059e05883cb03d226cc0b382b71bf5059e058816713661c5423f8a09007a0f2c0e48b591bd633746d3818306e208a4157838f0e1609fc1f082671ff509fe2ad884d0afe374a0e4c1c3079626d20b3c0b10b1e059c13f8767039237ea13fc1671412038c2c784cd0e2a1d9c7028deb04fe369a0b3c0b114120f2c2c7876702ce072415bc1c316f5072639e8571031207220b3c0e3099a1c542c7876702ce070c5c28b6f04ff1a24385939883d328246948a09079627a20e4c58d2b56055c28c848f09ea529479a83470c4207220b3c1c3168d035666982811be102c605880d502ce353413f8cfe816303540588ae882cf02c406a81e9018e13240b38ae91cc633fc7228b631c71059e063839703121cf4ac2857b07c60e140918c8504620d9436b88ad05a9031e9b980c7029a18d41ee40c7872e23040d68123018e14fc4e040d58162059c06a8263297d035606a80b103d2177c2be8501056e00f425685550b6e1654305884f15e6342c7218e4f1026021c4458e2c895b07a405880d50bbe561408c82b7007a140423cc57d0aaa16dc230c8230b290dbe571890115b90ade24685010afa155426485b70b2a213c41482b706de182c5798d0b052232ca1b7c4c91992361c6c1843d1b2d0ade1cb81890e7a56142bd95b327c20f8c1c281190246321425682310dc20d9449d84290f320b520b3c0b102ce0adc2ef416781aa155405881e90afa14040b385b70b2a213c444836f038a23aa1b7c5010aaa15f42db8595109e20a4ac281190c8903562aa80b103d213242bc80d508f256ac0b48d771b9625945658cdd1bd60d1c6d386e906de11849ce82af064e165408c896088f303540f480b10992177c2df95d70f3600f42588479159512c6264879b007a1554ac28119159612c4427859508c237aa258c8290c89035605880d5056f098c15b40d58162035415bc1c52bb903560f480b12bae177c9b984b101aa059c3af81c5056e2ae23edc119039d1e6e2588acb1aee11e670384791bd51d7e0e28af282cf13244e940d58dda055443340b181aa02c46fa40d58ebe02c40f483a32bae0f2c6ef8deb0f36035401e83cb0fb6059c13d8cb28f3703541e583a30f3635523afc0b103d2035401e83a30796561408c85551bf6377c4178dea816307a406a80b11a9a09f467f40b183d2035401e83a307961fe445580b10fb633d2058c1e907461fe4455855501aa00f42df83cb0992163cac293e11306046404080b1199a33d43af8cf28ff309f43fc482f9152208ea7c86448ff307a406a83a307961fe43cd8d3d1a6a25146a9479b9a8a34e43cd8d5c8ff307a406a803d074616fc1e584c90b1e56149f08983023202040588d550aaa14046a28d390ebe34623edcd0b02ce33ca3afc4530b2a213c3eb881310d2208a06ac75f0dc6035429a854102a605342e387ff132e00920f4c1e9116d1e8628482b683d31e840e181e91be91e865ba81e983d22d9446f81c30992377c66e8d7727ca25946f587a108a6213c6e585948f471c2c5a345e596622d6413e8b3883d3246c0f4447988c2182a0f4c1e9116d0ade193847883d3282415b803d11be070c69485e51bea05a40e1811d1c0e37ec28081e88bcb00f42f281c31bea060c7038da719ba1ce4a548549871e0abc3fc45318a02182a15bca0911be070c15b4325855e0c9c4bc42b7807a0dc44ab847f0cde0c943768169114e055429f8a3f125602042e883b1056e045c08c953f032e1e8c4158df51fe637ea192c957007a34a41b88df51b4e337408e838f055e08a41928dfb2b560d1c78d86e11b960c9c4ca85310fb614bc4178548864b0abc641832512f1255e6948e050502337246fcb59141213764da8b38814f25a405344c98992287415f8a09007913262648a1d11be23a44ab84dd2bb5255e50b88df230e37242648c2d180e13244ab4a23832242d246fc4c90c8319045f8416b82d6237ca0580b6943b22dc15f8a1d007a287e8c39565276e14d41cb94b9275128762648a1b97e207145334a1789922ec24f1d3e91e0913264f18a1711d2068c26481bd1c0e33746ef8dcb087a37aa50cc1bb1595034e4ff89ed01a6189250bcdc913c528561478b20915714244554a1388be37aa173c2e70002197a508c6e5169d283e48f806e93fb132c4fe95028cbf0ac4776865f1311283694884d9254d282eaf086388cbf063432f4a098dc6054c0a6863701aa0e5c036869085532c3c1958b1080630aa49f98030940b1d5c362875a9407143c6694a018e2e051a4ffc231019e101404a807e93fb188c27c49fb9d9209ca4fbd38d265e13648e1496b8d5e088462142ed83de0bb2348c96b1e7d0826348820893eb27d435286a926cd27d69b886af26d1249649284f493e705148dd49f188b2379a4f6c10500d617424f5c06d1321278e0db81bd16b123be06180bd15c1144e2898dd08eeb11fc4f5464183862c22312c06d004913263209187146911a60de8b088893343c224803d08d206f40e18af911d2461c5de8bb9128a2eea234cbb5036e06ec5998a9306fa23a4213891911de347465a843d1a3d112601e8d5d178606dc6e48b38846b0ce40ae870f0636189427c40a796460a5c59b403d814e00f469441c18b8a3f0201ec03d014e) (q (ReplayFast.packedGroup 6 0x752230cde11bae367c6f683fd0f59117e7038df512b635da22ac3b3117d108e05882c70846115222cc3390f0d11562348b5888472d64058806513be2ce2068c6730f4a108c3ba80a508fe114ca1780d1020a1014a6744538ce61e9421180a50f11112614e8b20887b0ce432f438f802e0e3a213d5bf0955108e1d78650883724641dc44198c6e16420c5c18b11a910362248d0c87c3062c46d438f803e1ffa1b7c73f0f910c0623e87c085ab0a2c59c42cf80ca00f2165c3cf10e90906851800884532f4c6168ba30dce211c0fdc62f06664cca0fcc3332a2505462aa857d08c1035606a823f2c510356319921e8163054466e815101aa07e405881fb04820b3c11482d50b260b2c0999471010210741d8897d13a10b2e28782ca85f717c437e42d5816205440fd82cf04520354120843d05aa0c02167c0d502a207ec0fc93e1016254ecac282410596046404082fb065d09065f181bb157907ee0a880d503f202c412082cf03f60cbc1b7840d1b950dbeaa0888f102e2244422865b06de118c21188190b020204acd8be683f70b3c1208151016207ec19789ef2a510b3e120815101aa02c4264832f1ad219246ea4241816205441f08bef0b020b3c2ab838f01aa07e4264858f065e144c2318595109e204c41482411be6103609994710136239a120cd75093a0ecc3748685095214b420d841904821d8c9848935246d0f86167815103f202c4a9d958527c2046404083e1065d0b3e0a880d503f202c42648d691bba54ecac28dd702320cbc63a86e9066618bc4ce82ce87c71ba419389ca871f132405881f901aa05441c7832f07c6381a201c6e91ed10f8ea9d958527c2046404083e185f637d21c7cd691bba3764a9d95852be2375c08c86e90c8a20c43c082cf18e90da605f8de8860329545b18be485ab06ec55f42cb958206ec5f3422997de06ec56441fb8afa16045f441ed8cb6259a0a8c1bd045206f40588a1b037a07e40f680b103f60e3c0a883e105960cbc3248c08859702c416a8403071d054626480b103f207b416a830103f60e3caa08891108a223c40b888d0fb2196c1b4815102ba056c2e3959b0d0a0f8c5ec86e707120abc16581d304763a8a201d5411122211444788170cb60f8e1b7832e87c304cc28c848f033a51c40c08349012201ac2a6438f81620c041478ba086e7227caa0436f88c6155c1d988c70a561062180c1bd03f256149f08081023254ec16a80b118362fec17dc55708c60ecc28682fb109e1654295852908a90bee40988290e310b560de80d50162301a13fc7fb2b0907b613f80b103d909fe0fc80d5016206f413f81332a7651c40408c2d180e550432d888f102e2404609427f837a02c4b0280d50992163c466827f0ec61a14aed82fb0b2a301c61682d5110e22344158c1b0e721b94820840d091a308217dc84f111230b416ad5411002232c5e4427f931e07e20ffc347200507b60de8a1a81ab03540ff8a19016207b20ffc0b1037a07b650d80d583f2562c48a82fb2bbe17ec08c84c903da330466d8cd301aa0c041d88a0306dd03560fc93730bf6048c051842706960bec0f6958b19b61324660827f12c6334466c845f01a907b60fc958b122a0becaef85fb0232132416a847f03da35dc0ff859306020ec41b78c7911da5674423436f8dd652a4a2c84b28603028c9b985fb024611fc2bc8437080a26420ffc2fb016207e4ad280a3122a132433081fe83db132416a81f90ca211fc17d958b014617ec48a8d75190207740f6859311da1a14911833302fa47b216ac30103f2562c17d80b109920dbc16a80d5065e284c4f840d583f2245417d80d5016256944ad832e85ab0b546b9436f9c060a0469340d581aa3482180c1f90bf6048c9b989ff13210bee0fc8427069617ec0919373014602c40de827f12c62e2216ac281089109feabe899084cf053c4d64167872222040b3422981622ec20fdc0b103f507fe6698c7903ba07b20fdc4c917a507e605881f916b206dc5f841f9837a19020e4c13f031653ba05cc519091e16340ab84f5298a18840c4873d1e6a100c0ff960f11320c0478983470ba502c605c81c90bbe02c40fd88b68393099c05881c92a7602e426488d104fe332411481f884ff0724058953b04ce09fc0e28ddf1c0e0ade5b18dea84ff099c0e480b12b360204a9d80b9151e2b744a58af3111e196c40b836e84cf02c40e4953b0172031c01e826708de07142be87b51c0d099e2be8af315c62b6c2ac84590f6508a6547846b19e507e62be87b31a1507a634d8adc839302e445b4167864e1c2c3de415587fa257205cc0b914123374694827b190502e60e180b9016214845a381c90c6e137205cc0b9016226cc6fd80b90162070c29089b316f502e60b38cdd02ce07245048155011200f41ba855b03060abc2be89cf1bd634a419385090e16114c1fe838f04521654426884f10a21f7c40f83e110261deca7082fb0a5e1cec20f873503f2136c1e780b882ab059c0aa8dde839302c42908b5882cf070c2be8155016214842648b691682142438585e50aae1b8c0a08b6f1096114ca5687e482ab02c41e58a09007a05540b389b3039235541b9873916f636fc6819577030615220e4c0b1141200f40aa8167136616fc2ac87a11b721ecc22c8db082ab56b44538155019a26b431241678162059c0e489b31cd5) (ReplayFast.packedGroup 6 0x160437485051c0e4f84ac281232b6601842668077015205e41c98eed28aa0d6415c952306b901de19f958502460e1439e8061072615bc266818718e625bc642898510b609bc0b7881500ee548c103849b0aa206842cc893d171a1a4a2c0c33f00c20d3c1c9822b1de515fe2c281850e72270a2bec03d1ce115e601e8cac8ae700f461345338dd21414299455b8ab600f40dc82911739156e01e81b9175907e628581f8867f11ac0a8833f0ab30a542abc03d1a110cfe235806102a20f5c14d945282a74f04868406180c2054cac7833f1a1d148e6c584af1ac90cfe19f806102a60a24ac78aae867f054c030833e881b06e45e9433fab1e35da058c03d184a02c42914153807a01840a9840d153237249db88e91aae14d46a4833f177e1bb468b84af1a450cfe01e81b91a45054e03084790aae15642aa88e9067e00f4562815315c9156601e80610aaa37247384557807a1bb429a93b71b2511e601e815108f211aa2aac03d1b25153e01e88e915c9152601e8ce88a4700f46ff8dc91ae10b3e01e815303722f7473d89d482a700f42578ab6816306e45764099807a51ac55440618132018429180b102a604cc6a6406181320b3c03080b10a46054c0998289139914c671a86550ca633aa167c0b10a4602640a981331be90266058852301320b3c0a9452f868e31ca0a9c56f0b1652cc44d939c80c302c404c85230ade529c2c58743057e0e041a79403106a4e7400b815308aa0184031852f0a620a24574453185120cf419888208a5f133438a868511da117c93c91c9267613449bc817d0f9a0bcc9604523807a148c6ac4529807a3702291c151051211aa0b8d3fd15dd026604c8d5d0162148c04c8171057e14a4295cd290542356a291c03d1ab202660b882890a4602c415f80991c0e14a62b7858b030e54ec9f095b30eba2b5c435893b2a7a551a04cc0b10a46529c22f84cd0e2a162c15f852d2b0a4f84ad9852b0246026429480a88a5b1d84493868511da4e6a295c0b12b0a22d49f095b30b160d3c04b852980ae1152291c171067f0a240a842bd807a4ff20b8ca9f016211ac2c5856f057a2bcc1c29585038a2b5c43f8c7302e10af615e8aca816302c42918b8b067d148e19f81b90163148c058833f0ade14a4a018a6a8a532ba40e7811911e65772291c03d067e148c5df828914c1148e19f81b9007a2a641418a78867f0cfc5f841e38a3a15bc099847b07f214fc49994a303c6056437e845f0b8a444488c820f065e0fac8834159ab36067413380a902b2016c3ce433fa97e500c6fa80b102a2157c246856f07024e7408c80ad0b0a06146ef8505067e0ff46f54501807a3e22226c6550ca6333a167c119039f123428281ce81631404167844d0161144e01e8d588a032a7c167c0b1059e14040dc8c2c8a032bcc167c501059e02c456b8a69037209f45d84501816211ac27ec03d08f306e4613446b807a2bba167c0b1059e2a7c226c1b917850b3e05882cf0512299a167c1b9057b0a2c57841bb817e06ea0e2c75d0cf9070e15e9602816302c405694be837b0abc193955c8377123422b855d0f8a0b3c7604161807a392a058cdeb1c0e03849f0953b010202c40a8875d2a8e19345658bf11bea377c490848d0aba115c77287c482a300f470040b181c2160c5f88d291bea377c702892101c606144aa848d0aba0ff42268ed9108502766f2803d837600f40a881c5013a02c40de83d714cd00f623c846b007a05440e2809d0162058457581c31496500c0568ae90b6e140223cc46b007a05440e2809d0162058457581c315e6292cac29403015a0464568847915d111ae0a881c5013a22ea0a8c151031e06ee04e88b682a305445ac80b108d60f5c28981bb17e111ae05880ad280602740b085df0a2606ec5f88df51bbe00f4235850089bb0d1c0d641518a26039c45b80e71c0e561408c80b12806372426e81611bea372c6bb84fd02a2177a289c09d15950b76115837b05ba1724126450f94f60a84658450d830e04c419c90c100022422284c22b072620549ee82070a460c6412745018afa14c205eca65017a2f02259c90f0965137605680b0817b030405e8c1089b7186418d44c98f462dea259c8ef153912c688890c709b243f2256c5350a7e22f43f184c28957444488584cf21f90dce1d9837283371bfc8e2819a88d3562c234446fab5e52d2234d4f51309118e0da8c1a88c30d24503445f8e16369a0d4d4132abe018c0d4445587ba06aa211cb2516760774588433f8e721bac2d842cf87660cba13cc0c308c109de33c843e83ab029433c83832795027604e81d4836f15cc26289110981027604e8423031e02c40e181b70c82381c16786491bd5027604e80b10b1e1d9c19f809d04f2163c3b384230386381431584830c764d5204ec09d03ab108c0e18dd2813b02740ea8422813b027421181c301620b3c15f83af08aa26cc4b2827708bd115605882cf057e0ebc04e8423038616fc2ad827713de16544278889278a381a04ec58f016202743ba854f075d0276058842303aa027416741d5836e063c320409d8846070c2ad896504ee02746e58595109e20a46ef8df5023a115204ec423038609dc4b282bf016219c42ad89b30ae627bc46e85950de6213440e8ddf1bd6075405d8463013a024c1ee81a906a23a5c03582d888c726ec12841d58bb2)))) (q (q (ReplayFast.packedGroup 6 0x52541e3957510ca13e219fc03d059e05e40bf803f0d0a3624104938b26f638a41fb83f526c64c2415b803b2b290c3e01e8cd71eb237fa167c0150bbe0b3c0adc5750266123cacd8519123e239c461818102b602a2167c209007e077c1564209807e1d8a0f1d28b07ea4aba04cc1e30412514c0dc9473013100feac281792b0a048c03093e1002a177c01f88370fea015c054403fab0a56cc030803f02da077c9e082cf28a6156401e828f15150b3e01e8beb041243320d0c03d135637ba033d54712760e142bd8061002a177c90c897d2b5e2e340d080670cfa13e40599410857f00f466b8def1b9e144406a42b7885a338a157c1a127b6185a156c03d0d0a26fa138d5af0e021b4c10784f8841300f466b93f91ae1078e01e89a483bf00f43ea8d71066631f20ddc03d1c5105c60b88ca50dce318a0b8c6e50dd2319a043d32b25ea0f9c9b54077807a05c2034d1bf034a4472030c061069e015c0438061002a177c2c4856f0a36169c1a7815b2afe01dc3b086bf04120ab413980691249030e315944e81630f9c94a408780c20d3c02b80b1002a177c030834f070206742b7939d0b12146c2d38077010e55fc363815b106e05e406140b180c20d3c02b8077070201840ce80150bbe15bc553834f015a4e740ef868502b620dc0dd80b081871a1406188ed03722942061c0c301de445a0ddc17901860cc419a8a6c8187467421d90ea816303843428a9315822af452a8abb157e23b40618604810f018403b856f002a177c2c4851b2b0101de00a85df00c215bc056957f15ae121a030c06102a211ac1eb84fc80c300f41c0819d00c21a146c480150bbe11ac0a88763037215cc41b801901ea42f402b88a280c300542ef846b02a213f4ac2812327c2228c02b8836802b005403081bb143e00f40dd8077002a563c15f80b1010e461c47483b903c606e42a48ddb19ae20fc37289e30e99078e01e8beb059e305a043c015057e563c03b80b103760ee404341bb80ee0054ac7837d057e0184266822b07ae143405880872aca025c28087150ec603bc9d2912a810f00f456282cf0a9d01de6e48015802a0184063807717a60d140dc8077155d005603b8015010e2abc14a8cc8810f005403b81e300ee2a8400a8cc11ad2021c030833f055e09c4a9d875d061e1fd45e28d6d2a8e35ac32681ba855f01dc19f8061002a0d141578761056e160420642af80ee0cfc0308271055d0d1603b8d76856f2aac14b8a7e802b01dc19f8061002a35dc157c40d155d08e65e88ba717962d8c5e441e3954235d46b48d6b16c633020e2c55f06e5069e1ef84c70a7e10b42d2416f8b16149a0acc68511da441498a80f508f60e6c84c407780ee0564030833f02de069c0e2833104720abca01959b03c6031ca5c86f4855f1b9c3a184cd0e2a1a1415b83d7018e0d14157870b071212bc81e8cff03a638e21a2c29519990ade5ef84af183508e62668715067a299c410839715d22b8c28e81a90e362b6a0e2c33f00c2071411c8c2d07ae0a54685423984e22b5c0f1c29517610716579827114cd069e0b78159038a14b40dc86e70e720e340c2833106ce2ae40d382af0722500c3f08a8f0fae08e41a241c582de05641ae41a795720f8c574416f80c205640b781a715962fc41eb80c719ba0adc6ef41a79b4e2b2c1578327034e02fc6f5416f867e01dc0ac845f099a1c545658e070ade0e1456b81c50eba31cc077912a82b3078c030833f00ee0e4c0b794a706de1424a01815909d2299c6038bb116c6304a274c1b909d1056628e81330ade0562284c36f067e529c2848a67294e15bc60d81cf02324e741c08bb105222e8a284c33f06de06e42b78ae9039e04649ce838109d32a3c1478a7a86df018419f839302de529c6168061067e0e4c0b7852c855b061c1c087a7012e14220f1c33f294e2fc403b8061067e0e4c0b782ad1596529c1b782672806566c66e8deb16c602fc6ef84e903c50dbe2b7850f06d333741488c8282b30fe40ac853f206d0ab6030833f00ee0e4c703816f8ade061c1c2953b15ae07143ae896f06de24ec483954680ef018419f82ad0e861d842c0853300ee0da4385816f17bd1606063887282df370c2b7816f052e36eca018ccc8a6701dc22f8369867e133403b8715055a1d0c3b086e727361a1428e8927101a4df2156c2ad099a01dc38a833f00c20cc41b487610a5a371438592c50bce30b2296c1b915e50da6030827106ba299c1508c2a86bb54ec1b483e306b90da60dc8ab8855b01dc22f84cd0e2a0cfc0308acb06d214b46d282ad17dd0da61388bf12a76369c1f18df4855b0c9c1578369034d05be25781cf1b8604640dc8297273a0e0454040778a66018419f82ad00ee529c0b78c2b183610c49c7858082df14cc0dc8af102de14ce030833f055a01dc702856f0a1e33741498c828a1f0e049ce8119039e37d2156c393294e15bca9d81330a3a0674acd87610696169c29f84c3294617dc37e93d91f0101de19f94a70a1e30ac2878077067e529c1568c2d2b0a04645d88ba30a66306a156c0610726529c2b78187070208ac056939d0232306c19886e90b0221ec3eb882927721914156855d0d2a30122c0c5050dd220b45d1450f80ee143c0dc8af082fb1ba4282937b02fa4b0a287c16f00ed0d760dc8ae882df0a74287407780ee54ec70340779bea) (ReplayFast.packedGroup 6 0xf459a44e9807a348a25ac03d1c75112601e8b7c887700f472c442f807a3092214c03d1cdd108601e8e3e881b566c13384b4834f15a428e87d3026e069a1d7c1390dee13121c8c39107420ebc10b919b09a24a52201c223043a476a1f1d26f245a085495b43afa47613448c743a1a556085c91e4391a3ca43548f0438ba2a2459c1f4915a8713299c58481bf17e10e1603980fd202d0e063ca895e86e715bc9db803e86df048c33385c686bb4edc03042cb88b60b2a1add2d719c6427a1a7c73f0e8201421a2c28705062b1a19fc34723090c961a9822d06b50b3e01e940e84e300f45c081bf1c0108e63f7823d047e416a114c04b02a108260818fec83ff15ac3fe41598726271406940658ace0224aa0865b07fa223c44888170efe1084a1a8196809700f403281ff009626646c68b771cca4f1444387df036a09f460e8d4f0c6e1b8c6de85012755012e0ff806502b24e7c5bd804b0e8e35541458e6880974e7ca538d8f10120cc413e804a83ff075403282fd141207e601e89a683ab0564a5380650e2a075414b94a703f207fc9cf827d04e107fe5c281ff0e8e2e1a0fcc58b294e199c28e88a50902504c16a41d582b2529c38a939f0cce07e434f941303a907e6a5381f91b2a1d1c2918d9683f3162c45284811b29059e38a871a82b301940ac828f036a2e8a0acca1500cb00f40328e6703f201941a7939f059d019601e815900ca39c403281f90d3e059c0ac8209294e162c5c38761272e08e2104c06502b208240328159170d019601e81f904520bf41458d0900ca356217ec03d1351096e01e8b8084531ce40fc869f02ce05643b0825b03064f14443888d10560bf414581b5064a529c9cf892704510c9660d8bc30a3a304c5fd896d0a16279a12dc44903f3059c0ac81f91cd600f47338b7b1cd24f140da888d0fb2120461094a70b1636fc45289871cad07e601e815903f239c40fc816702b22e1c1048e730b16529c24088a5047337141928e62841306d461641f982ce05640fc8209047200f44cf8d08847300f44cd420983f24f14446882b05fa221c0c187390412529c9cf82390eaa08a211cd39f0b16529c24088a504531f7c19883671a9a36ec1c5870b04b508260fc81b50ace2fec285822883f300f40fc8b8083ff2dd42578b4683f307e45988b8516ea1dd42af8505039e10c45b4888d1056100c47c41f983f212045c241f98a3a1b9ca4d8b31075e2da42b18847111a1dec59081f916c1059e0ac8d971b1e00f46c981670d3e05645a08239294e1d54291416782b2365c6c7803d1b262d0411c94a70b16365429184811149012e6a38d53009634520acc03d133207fc0ac81671682082411cc1b517a508266ca8d8f0cce529c03294130e2a07566b28d0f01c635fc6c3870b0d124cda0b3c23903aa0d3c11c833f068a2c241458b3904122d1c0b38b60868b0d1410481b506b90826133820886bb00f44cc851d0e2a2f7c3858c1312da1c6c5fd434585160d120eac239067e07541a7cb7b036a30820eac28b069e11240ea8331036a060c60d8c13180e0bf42b0897907fa209c1a18974869f2ce41a2c1b517850cfe61581b5170908e601e89990cce529c0328715282608e428e82d5059e0a2c68c8d33055e351216ace691c56370c72682af8e161c6a11cc239055e0b3e1458d54855f0b5414582719a320c946a642399cd2370c730832517090826009806d12c50566664803d1332056433394a7041214746818b31199a0c9467f4209a82633d4681871519ce277438d41ff807a266456b874702b1078e33785771256225c51f4159976202ce0da8b30813300542ef88370a5e56aa01fc061002a177c01f851b0b1215bc2d38099016620dcad58761068e0fe463940b3807e15bc00a85df0b12146c11c83f90166123c48f88e68167026401f80150bbe146c2c4823907f20184138820904e200fc00a85df0b12146c11c83f90d1a0264342856f2afe169c35f86c700c202cc0f1817929664e740ff81b9149d02ce13880b3007e00542ef85890a3608e41fc868d013215bcabf85a70d8e113c19d868501520cbc9c0815884e302cc01f80150bbe162428d823907f21a3404c86850ade55fc2d386c50d8e018455382710676078e054832f2702078a059c03f002a177c2c4851b04720fe434680990ade169cabf86c50d8e113c030815d01660b3c157820991da06e410442af8d0a0cbc2d682af02b3021c077815907de0fa497542cf8d0a2a9c1578270816715bc00a85df2afe05e4a5980b312bd0abe2d6832f03c7021c1ce81e284e32aec5648a83157a2b041d9865b25f909564768aa70372067211cc0150bbe00fc04c851b0b1215bcac0419d833a2f343728bd0841308e40cec6e7125902a60ad819c813300fcac2953b27c215bc00a85df0b1255fc03081230a3621fc04c842f015221dc214805700b656bc349827303e5067649e8849256e1c9c9c4415b8dc22174424936d0e5a4ae204cc0150bbe00fc2c4851b10fe15bc243957e80cf195c5f1403f80c200542ef803f00ce08240ad803d013205a46b1833b0559056e748825504d21ec40ad4099807a46043428d89013248da033c0150bbe56149f0953b02f605b403383a1033a1b041388428833b0e84157403f802a177c01f82cf02e605fc0bc833f0aea3a44247819d2b3625f448f83490bee)) (q (ReplayFast.packedGroup 6 0x7860c88b5083ab0d7c4de41d38fda0f1442c85d2839f14e418341c5809623b20d1c56b0a7628fc2a088ae832f14e4239418f823e55fa0c2c56b1f262b520bbc3d329e60f549554167829e110a09dc22d012601fc203867a8263146c08d40ff8262563c07f8af1037206cc5aa40ff8262563c0d18e41065e059c07f81770236563c720851b272604ec5b983b30a224bba0bbc1b51c0905ae035806d0206040447289ea82cf563c2b6885506fe183c9f686e10c9a50cc08d81b51bce37c46fc8511091a1cd208dcb5502362de207fc1312b1e059c72080ff12a606d40f640ff8d0204c4ac78167089e061472080ff13262d546f38e070ace0de404483fd0b0e1ce491a841f10161b8440d87a9032e046424f82eb1be2478c28e81e081ff563c07f81678166336207fc63b0d02068c197958f1c82059c5aa8e0701861dfc0d1832f018639046f383fd0c760ce4ac7844f010203fc91a956b0dc21b940b587911be1059e0da828f163904c622781a31c820af457886ed0f5a1d7c2ca88e92aca04c448c843b010203fc36985810d02449c20e9179034a0e7425191c7257e05dc9ba4143831e307a08dc17d0236050c22485210bb1050e08d817d0a3a050c290953b122a522c474959b181e30a4a4d8c03175e3654040844f02a9050e0be851d023613345838b6d294e199c6e1941302ce2d7a08dc17d099a050c08d856d2a7614740ea8139075e3dd437b853f098e0434452417d82fa2e140da818f9cc238ac6158429294e4e7c0c78141038a0f3c72641c58a0a12346e18d5b06561c2c270883b0fce0bfc658418fa94e133438a858b273e199c0d594131c9a0f3c6e18d5b0e1655c465881f724b505f6214817d031e13fc73081c527c256141b78c2a838b1234ac78d951a62073c0e294a71b8612bc73941c5975e2fe461481c51805073e1e585fb0fb630a20c7c17d085230ac345876127c20dbcac241678e16059a0bec18f030a161408d81432b1e562cac28d9502323904730833106ce1234374855d1c9a4ef41fe8827106221043c083430599050e7398b85023616140d1958f1b2a0cc40a1840d1b860514385880d09bd050e698836d1b2a0cc40a186810dce1a140be848d0a0a073c2af84310afe046444694b310561dec25487370dfe074c6778c43081e088491941d3851e325c1fe8c9e82fb33ec1478ca2828711f42fd817b2935046e2c2818508921bb432f873906da046c9db918711d2154c25a843b10c60ff4293411b8dda197c1b687690cc2365419886e703a610ec1568685091a14140e788210abe10c408d857f02fa4dec3838709111a17ec0bb882b096a472c254840107fe050c1da41d38dda197c1b6838d030a2454a4581332b3612d436986810b0245e4040954103a6223c1a082c104851eb6376865e8c1f15b430747a78a5a0a743d2c2930b1d1e8e99886af265107fe0ff869f14121c620ffc7a3051607fa3d1c7a1294e07fc9cf869f12aa038c34c871508be18ec9c2445f88be37ea3d0c51b0da11e7622d84651ba918b60dd862d03fd1e6e2d594930b491b4641b89a1019a125c4f546078c764aaa097c6670b1615bc3fd812f11a6181a34cc62b279d18b61458dd2893b1c2c6d842cb8c5a32a2157cb6f079e2d820ffc2af273e351424e851b074634a40ff8b391a720b2c699449da73e0abc33386991a66351469c8d55093a529c1d983cf2826355468c87150c561c2c99693bb25a51a669cf8d551a8a199ca098d3308b60f3c34c42afa73e1b446a68667294e4e7c28e89b328261c5468c8d45055e3552368d39f1a651a669cf8d55294e346423e871528990b2ea53939f07661a6468c880f10f60cac288862b05961f1c6aa89d91a1d1a669cf88890d32357441488130fae0ecc23294a70aca4e7c2b68d191a8a222ca8589870c9a343cafe86e103221b423ccca83090233623c3c417215d1d16372855f0e890b9e15882e7156514c62988cfc8eff022485840838d36020c5b443b9802a177a09ec13d07710c860a8867d02a20c841988554864311ac0a88321037e096c1bec2b1002a04c41be88e91b92177c8608e8502ba589c18d452d8ab215dc14b852c885f06d42174767885e16fc0da86568c830cb4320475f8bb211240da85948eab4a1410c924c8e9b5484a5a47479206244c35586b326fd15360b9854c8e83579ca9b473fa6824c6c6c292e4841b01ac106473b814a19cc23f84388a2b0fd43f9883d0a291cd61fe855d0766114443e403d807a260238cc03d136d1bb601e89988dd700f473d46e3807a25fa1b1c03d06c5001601e80048daf00f46c446d3807a33b234ac03d1ac51a4e01e8bda8cfb00f473e41cd807a073233cc03d197519c601e8bbe8cc300f4510465f807a39b232bc03d16fd194601e8ac48c9300f47174515807a1452322c03d1ca1190601e8da08c6b00f460b4633807a37ba312c03d1a91188601e8e5c8c2f00f460e460b807a2dda302c03d1bed072e01e81ca8bcf00f458245e5807a2f722ecc03d184516fe01e8dfe8b6f00f46ed45b1807a373a2cac03d1bf9164e01e8d708b2300f45d6458f807a335a2c0c03d1a0915ee01e8cf88aef00f46204559807a31f22a7c03d16a5152601e8b668a6700f459f452f807a2dc2296c03d1955149e01e8e488a4700f45b5450f807a36da286c03d1939142601e8d3689fb) (q (ReplayFast.packedGroup 6 0x9ae16c89630209050e95a86ab2541030e1358277036e0b241d386ed15ae3904698855d2afe06ec3f4863b05fe04c4a5381431be2379c06183b308a24b620a1c1b5028509ae13b81b705920e9c3768ad70aba16942c485051a62046c0dd87e90c7609ac17f83211b2a012c24643218672103a164c1b704ee1bb456b855d07061d6c33b83c3076a16942c4851f03761fa431d849f06420bfc3b682c88a3f1bb42ae83b5036e09dc1c1875b0cee0f0c56b850582f206ec31d840f881e0e7470243b582f60ed437683830aba06dc13b875b0cee0f0c56b81bb2afe05fc3f4832104d60bfc2f082c99b2a3fa416442ff8e2a0bfc23943b58dda2b5c31d43af85b224c20dbc2770aba1bb41c188a50a3a01b4035853f0b560c1c0db83af09861bcc3a781f1024e25c213bc6ed13f20ed413b449d80f60412246c11d1be1119614e828b18b5112623281ba88671acc35492a285ff0bfc22f4341868237c2164c2c90d690f3e1099244860f541418383c6874715b41a143718a8e125c4918024849700e402e93810fd209a42c4851b06e20dec037810515aa071c240802502d6084409d854704a6092c3a780a886e3083c2dc8fd086c71bb434f8764865f17cca2b4155879e06ea07cc33d15d5031e0dd8397018e03e42b5847b02a908f6197905f047a425a197c23b047e4812190c44906420f941f4935086434b7c1f692f482ab162c754948281f3031c1cb832101f2055438a4321872e25b40aac58d283503e60638a09072e05fc33d87b10bbe1c6c0b040c79412031c190847b0ad60e8a06cc4c9037e117a063ca090866031c06c832f12d90366504843308d60d8c1b880d902aa01bc01d803501f105561b880d914124f048c6803506c610e4360815481f31e4c07c907907da41d2219c56b06c60e8e2c5839721b2520a1b1c36308f60e2e33087430ec50d8e23d826306c50dc61cb94e7141216d42ef896d0cc21d0c28087150ec64cfc1e7816086cf182487890fd07d244321b1c5011ef50d0e3a18660865f098c5234327876606ee0dd8dd283f73cc49e041bb864e2d840df8adb03760cbc31681fb1c56146c41b848102162262193c1fb065e0e8c1b981ba859b0c9c9c582cd27350c9e193871d0e524df2193d38d0e3e4dba166c72326f507ee0fd8b611c46374c0dd832f037e162ca538adb1b6218b4715864f1c5a20242578e1c83f7388c0dd856f068636c40fd8015276e35fc19783270b1614846e98e1d059a14143a2864f1c590d0e0dd94a7065d0b3631687a1059909ae135838a85fb1554310811d04b50afe2a085a684d709ac8af83e522a909ae1f6826a84db0d0c8da91a107d246aa135c3f3229d08c66988207ab1e0182102c3c72c420f120fdc49d1c4506662468887111a22c44ba418d914203aa0aad29d251e0f94954401b803604f63768762803707ec00d8205072604f44d7819913120ac419c8101281a3dc209ec231031a25b400d81fb04da055419c826b0d7a1ae423f810300fe04f409c86f12b8904f619c8207027a17048bb85850bb904f628f813d0c6e0bf415f423192da006c0fd8155067208144c489eb04ce053c4c5415588fe113c0aa86ed08fe040c036959b078a1b5c342851f08764c2499e83e706c50666227847f03f6055400d8205072626bc0808275069610cc0128123020606620fdc6ed000611fc1b0845900960d9c2df85b10c0a164c2ac8d3f03f5006e1c9801b0456174a00dc3930ba611fc227834b00360ce40aa81032a210556376804b0b7e02742db858f0b260dc40aa401b8462006c4f541fb8a1607ea2ecc19109f916064f584970bb114ce30a942886ef16046ca43718dc616da1b6c36d06ee163a1b5c65b0aad0d9e1b3859306d614ca1b3c36706e2153a333c6750b1d19862be86610cce039c01f82708cf71c1428081570b1a3aa427c4675837e2cc22a4c5b7037e1522333cdc904e109be19f826e8cc70d1c13a46618cbe15f22dac58d0b69197e376846a8ca3083c3d8459591ae228a15ec2bd0b290df619c837c8c3b187410746098c1243d41f291008c130fcc1f690ee85ab1c5416a460382161766035854c8ba70404137434386860fcc1f6919e8b0b16f483945818dce1ba472f41fb8dce07ec3a4455d8ada1bb22a9c1c12969149e10f82212509145628a8527188a3262293c6550ca630e228ace411886196c65744ed89da087c112922889db4acc11091e889c3087c00544df8d6e1a02267c0e72aca00fa041c237010607a224fc49f229e457c1fa915c893f127c8b683e722a9127e1f7849e896b0f0cacf84ec895342a484283e921250b0616086a10d461a9c9c1449f87d2454a239c473093e4d4c1f292f6893f0fb41f492e088e74c5c96983f326591126995931507e64b42221d1350b4d10ee3b186d71af910c62518514855b1d8c156441d8cea198a207c40f25024a0c1fb9284881f103c94f83f32555103e1fa83f125410af60ff82bd0ca1103607182432add101e3048603270d100658a8c75036a2e52121c2431c09042e29b810a87ff1fb43e943b5a97a474a1c6d141032241ba1b7c4cf09a247021afd243042e0f8a1a1d1b5235e0f948d2415f82be32a21a0c17d1ca50cae22d846517f90c1e2fb882481ff11f42d180fe85ff05f473442cd82fa3882160d391270e1ab49af424392aa34a20fbc04b1905) (ReplayFast.packedGroup 6 0x3363b187150a024cfc9be83b3261502ce376820b0fe204844fe8a090a021d8c450938c807b15e408a83f508d601b403586ed000a0dec4f580b302a20334068803c819b0fd4235806d00d61bb4002837b13d602cc10882d904a605441638579027604140668087036a0a0c338413b800a0fd4235806b05b20b1c0bc810109061b0c36286b90ef245d42ec90b48167084416c825312c609ac4ff8853027500161fa846b04f628242bc8151000a0a3c2c8400587ea11ac2bc811504f60cec0a880b30dda01ac036817302fe05e4002861d08020f941f5840d038e27f427c869104e6186c1a88347243618f4176440d836a1914474860a88034bfc090918104e61aec49c4005800a1002059c17314121bb4035806d01fa033c4b1956509721604096840d0166179430b84af0c691036217865681670a3c05944018c761da489181a5238509ee2bc82090b1e09ec27443f78ec61de21fac0e702fe0fcc23584cf007e00549db91870bbe14dc29a80c3038e16521f9c27108d506ee1fa81ba87e3119c0dd43ef88b606ea1f6c45103750fae28881ba87d311c40dd43e787e606ea1f2c50b03750f5628181ba87a70fbc0dd43d187da06ea1dbc3eb03750ed61f481ba87670f9c0dd43ab87ca06ea1d3c3d103750e0e1fb81ba822b18bc0dd4113822a044a041c69b0105050e2198142831f146c0c7418588fa06121bec7990b1d0dbe1d18d7884071844101436795b200fa1aec41b06f90b9e19c82e6825f048c0974345850a0d121a7c95106b90aee15d90268657039c1b9432181ce00fa18fc3a3076d0c3e32786ec860f0e8c25e42ff9b5a1bb216ac4ef11090b3e2f69456852f183c1a1428b874657f213cc393063d09de0ba83aa849b0d3c3e8420380aa176c10140bd896602f2117c3f1037508b62af85670a5d08260fc8679050615da0eac29d052e0a2c61741b7948a06d4560418b949606d45654177957e06d4521414f96aa06cc5f6412797c606cc5a5405f80be563208ac36f237213649b64113a35e4c6c269932c8087010c57841118b12110a083c45d037503fe8f195e51d6e12dc37c891f078d030e07380c301fe156c0a840ff802a177cab2883704c61cca061c66706860b3c2a4830f16c606fc291408789fa0a0c2a74083810633ca015c29b0055010e5718689153d00ae14f82851a49004e1c1873d0dda1574021847d0206040400987e9041e16242e183e10056169c125824d045a27aa015c6ed27ce004e1c186ed008611f40dd8ad70aba1cf401585a30b2e4fb43ab8677010e1474061801307a606ec31580fe818701ac03682090e02075424c821080271bb4021802b0b4605fc56b863b257600ac02186ed0b462b5c31d81750a36021c080839d020e004c22f871501864702083c0430dda00ac2d18ad70c7605d41ce80870202038c7028243081a01a45c840c3a9e60694891408780861bb40158597020205d40d5402b8086040437680871166021c0218383005601f601b810300d604e409388f504220822015c087022a05b43768043070611f40bb8101020606ec2278d3115ae157403e85410b36248c9f6875700d605e40b5898919ca041c088820900960d4c11582430196038c18a8ddf01860ecc944908b21f2494496791f9005652aa03ec6ed008615742d38115010e01f40db874f02da0e0c23e8177020206ec6988ad702f2062c0898013045e053a089c63b022508be1178283053a05f46a8418b8dda010c56b863b020206ec089801301c609da089c715015101f60218103069a1bb423e855d07061cf400f811300f9045604380430202040c3768589006e01ac0b6837109e9021e37680430aba021c2c485a703160e0c23e81770202040c0dd8d3115ae1cf4368806d00d618ec1b881d509e613d412995cd241e05cc1398115029e08bc141829d1ab508be2008511073a268a0a7c14f162e06d45cc414f85060a746a541159906053c7028115050e34820a7ce41050e347208ace05076618ac3aa40c39a422f9c13c8de0816331e4588811d18bd021e02186ed0aba021c2d3854102d60e0c3ab853f0186053c0b9847d02ee040c0dd8d3115ae18ec24f82d50c561c5411780b1073a117c97b83e7265902c60589284818701ac03681811252030a043c6ed0086040456b8087022a539c1ca81ff05a9045602c86ed0086166c081847d0aba0e0c39e806d022a094c3a7805900da05cc08a82090eda5764174411583aa045410840878dda062c021838308fa05dc0808103037634c456b95930c76021c128824d0e9e08acaa480e3009609de1218e05190618ac14380691769021e0dd86ed0c76127c0c095930aba50e43ad8fe90eda0b543158087045e0f54252850b04db2dec0da8dec845f1c54254936d032213220dbc04302060d34376847d0aba0e0c39e882504a608bcacb81d483171bb4021838308fa05dc2ae84c3004300842a3816a82ef00ec18340c3820650e4126404382ee1bb456b863b0aba55fc3f481b7070609dc25a81bb0186119407182430f3a010a0bbc6ed15ae18ec2ae957f0fd206dc1c18277096a06ec035806d018607fc698826b003e062c38a847308be13240258125097205dc0bf817505d254dc13682ff064214fc3a785a886431e241c281a506cd0bfe19594f30f2505de31d81bb00d6042c2a681b502ed0b2616c88d30209))))) (q (q (q (ReplayFast.packedGroup 6 0x1236073802b025a098c2ef82bd0b1618c407a8d9518fe2d54191845d0a3a06c44af811507ca18ec854447185420a6c0df8b1c825b04b423882a108e706fc5834471825a053c233c29f172111961938dd488bb1174150829b194511766f8829f18f1116e240863a88a3162448e417782ee296a1a1c34327e1110ea78831a887705fc0ba874088670c9c97c442f822a4d5220dc94115fa22743ee440f8ade0054a1985de881b1a7c31d83ef02aa1a649874401a6220ecc96d43298cfa10042ac409d8a1a0274194850e880319f4320438d871a0854a3e43ff867e4ffa1ddcbf3077625ca1fac5a70d7e16921ddc61b0f9d0ebe28d804a85970b2c08a8ca686cb1a64578435b84a2549a102d433023f14dc08f9381003906de1028af4827704ec0db8a5c827706cc09d41278f7e06fc0934349a2aa06448434345824e06e457f433b969e2c0c0dc8a4485a347bc84240a7814e04540898205946e06e45884113836606d453840a7822a029c52640cd80520332053cb91037e2bd2043c699040a2c7203fc03b04660f1201ec03d036606d4aaa403d807a06e45088e06807b06dc3728a4880530b4401e8087003605cc0bf817900da00a403f804b014e044c240810b0fd208cc0e2814b0d0a0c16182833b25be0ecc9a3433b876e0eac9754305a6424b441179314846715a41dd41e187a20ed496f411382fe05cc00d8087007a0b44036802900fe012c05381790c760b5c3b085ab26de45d48e187e902064cbc85a84d103c1029e17f80130c760b5c90587e9014e044c2c283c70442337464181dd1aed088690e9203076647da053cc7b1bf20a4c66a407f803605cc0bf830d00fe006c0bc858900d600f40b9817f0202505c9c094c71362569c08f860d02d608845d2407f803601b42c48029007a021c0b9817f09ea13e429b85470216125ca19816b0902040c08081fd13d60c1403f833b04661c3c34b8345174a01a40538242868b1a641028b8485af1a6408d820587e606d40b140298672021c00d817302fe0b5c0148715068a1204080863b069206d408d829d04090d2638a845f07e644840d291c0868b00a40bf817300361fa416b833900d601b4168803d010e05e42d5810b2a6e0d140a5835b0c761b0417f83af06920d94147871508be381c3dc8dde86cb2cc40da8cdc8483090406a83b704790d6e38a834906ca06d4264835a87e704541efc69918fd0ebe16c892927650dc61478b3086cb1c5422f835b822a26e21a4c715040a06d4641420596322c3c1f289f28053071c4f5817f00d60ce40b989fd05a2006c0bc806d040a162416b8087061a120408181010c7608849c0863d09ea24942a383710c360c140f780a71906090c014806903760f4c967422182fe05cc00d830d0202040c24089eb05a205e4036820500d6021cad384f90ca205ac18294d90b7207bc0538c83048600a403481bb0442086c8e740a7836a029a16bc06b00da00f400d817302fe0b5c2c481c713d60c3408181010692569c1ad4349a70213d42a38371060a2e92186c58902160c340c742d78fd20ce438a803d003605cc0bf82d7021612041a442d7867201ac03682d1007a006c0b9817f02f254dc4f582d70b56040c15f835b860a05ac5d242bf8a720afa16bc7e90e2a0b5c1a4c63b02c6044c61042d7868a0bf40a587e90902065c16b81212a6a1b041a483a9180d0d2616c80fd04e62e9216bc2fd02961cfc16b808106924b241f3930c86930ed41e8835a85af0c1416b43458ad2572216bc2fd05ad0c164b187ea85af052c38a8c0717260b5c6bd83a90d6e189c18c8ba485fb0f941f58c1485af50e416b83af17490b4601e80cd003605fc23e85ab15aa16242a285430a7e01ac036856b010e05cc0bc82fd05fe03442d989eb0ba227fc41981850bae1b04262810500f20b4419c804b070e0c146418dfb07ca00a2168c33b07320b4416b836485fb006c0bf806b00da05cc0bc82fc830b0ffc0c242fd95aa14fc23e949b05da16cc2e842ed88fa16ac56a853f0ad606143e9874f098a1fb2096c1b90366053c14f8b10819b00f4066812d010e062a096c087025a082e0dc81b316b106865f281bf1601058e08a8699173d04ee0df8be6825b00f4066c389010f006c1b981790ade4e741a494b302fe040c0488602807b05e40bf8173003600f4ac98087278100ae066802b14e20d14549402b80560a3462540cd98fe00ac57840b39a422b041428c78810f05e40bf8173003600f42c581ad072e3cc4ac9403d8b1606b41a8959300da0404469810b022d006e002801b067200fc1f9401b8af21bb4035806d000a0ce40b9817f02f2006c0b1876302d200f40a881150dda0334059917523860a3c043839f0bce0b645114087836a06940438963224502ce2a980b2819b1a1436b82fd22f500f6376806b02fe05e4163812d08760fac0d0828f0af5006e066800506721bb4035817f022a04ec34286d726d6075c31d8a87059e00f499092eb12b20eac00d93468277001419c806b02f2099c114812d8b8e51c2066c005067205e406683e504ce18144f5804b012251c2066c3eb07ca1912059c4c7091e0f7c3b7403da446084c933400586760fd423580050dda01ac036817302fe05e41bd803d075e04b40e3957b0fd22164066403d82fe05cc2bc83f508d601ac05986ed007a04b40e384e70fd2) (ReplayFast.packedGroup 6 0x133c1a7883706ba163404b85370716121406f805f2a5e06842174363846215e215fc6bd090d086e07e84390c8d07460e88401045e0edc96641d1a6864b9c1d5931c809b17fc02694eb02ea0a52026d4eb0202039c026861f052a074410d911b237a0d8c066820d0b463b244c9825905e2001a10dc3b50435074608090f7234e039c066820d1d920744943421b81ce440c8d880cd041a3b2494b81d184b20bc41ce8006809b040c080821b052a01340bd81d0809b01341da804f22350136881804d24b10746073821b057e42c488d926d237a45c4016807104be07440848773295e55ac06242bf876a440c84b916124b246c44a7802d00e2074408487768437039c87b9089259a469c92792f100e218440d2821b1105092e10785b90fd2040c01c917703e2092c0e3851b057e05aa233c7a708510d8e233842906c64e0a233c1030036119c959839d216211fc8f18471058e156412d8219032249b48b894c702f60a52238c01b08ce42c490591772aca16e412d820f03220a540bd917088cf42c4914825109da08ec2bb43218642119c99383ab2699119e1f383b526210c8697892cd07a24b6a14ac467052a0c841e992cc88cf4b9c9b383b526390fa61f483f11c810cee0d28c1a827704ec19d4465a6760eac983445d864e4b8a226c44d1bf511461a583471d9a09d4a9189c4889b15bc4a88d03051e32a2094c56f02510c8e63c8c7b16220c8c62f40a388fa4dcc05181a2839706d44bd8e0680cb31d463b8b1100ca30d2003c1a5000e1ebc0e5444b99aa334c6658ba9186a20e465a444387d6306a216ce0718ea196c61a43798b12132c2ea801c86d3377c2248e04837b37e45f68de71b4634940de8d9480cf2ea40338bec8247048ca59432b9ec20baca90863885530cd41544321852a4bc216ec14b026e01fa15ecb1118f631d463c8c3512ee317a14ec15518ed06c60d88e6883db381c2268cd90caa07b4720411f853a146c0ae811e853f0c9c977429d86ba096c14f846b03660a72150c13912990a7e1ae825b083215cc0da8150853310a438c84590a5a0a643d2429d82d215ca14dc633064e16da14cc429053a03aa14bd2a125020ed4948429583760ecc993429182aa4c3a137d087076642a20d0ce13020e1922096c369052a0a6c62340c7858645a2039c073018e037a06ecb4f064e2d2a063c0c701b902fe63c86e5190102ae0b7832b0056021407380bf01de03d409680ab034209bc23d93c70c3a413c82583d3076641443b7904884df039c9e3904c82cb507c1a393fe81e7214c115826e817f02fc07393f4817f05bc195802b010a039c066803500de1e5402d805d00b202fc14880f3120a0a5c0b283e50bbd05962c48164852f23dc0238a5e8523016402d82972216438487390c9020e0a4214bc05d049e016402d80e7052e431c87e83b309a243c42ef8451059d0a5e1db8107218a437c872829184320bcc635424f849e0a4488683b722010a461c183d321f9093e88590ff07a2444a05fc0e7006a01bc02e805b08f610b412780bf04e64f44146c28d21e643fc1da9112851b0a3487781bb22010a361d983d321e902fe05f82a105360a3205fc291017e119c5f6429198ee0a7c6f3428d993e02fc5cf4285819a00d474a427185ea2d1a123c247210a0ed4849424787a606ec84041b9aa4202a20a7c14f037211ca0f3c6ef052d030e1909187018506860738a5103662c441428b32805709c4073816f0a36177c195851d02fe05d40bd808501de03ec01580a703ce0bac9e380392aa2068403788e3048e1e54559847b0e2a12c20f3c0e7278e039c05380fb01de0684471803515ae01bca908795296a11ec88641a181ea03bc07385df209a41440f38a87034109c60b7832b0a36147404280e701de03d407d802b014e09c4ad78685296a2b5c9e388e320a109c607385df278e09c412a8ad701ae1fa44718155209509c6887905508f60e020f3c15501ad06862d1910881af06840dc81b3169902cea508442810b039c06b81e70656529c13880850a3a146c0ba817f0e2a564c05d80570bbe036407a80fb1daa41f4853839d08f6504c0a580b3211a0554144c4651bc1030606083d307664bda060d36d076a4bb2059d09b070a441a042c0ab01ae34a40f3832b050a2c442c5827107f231d4042887f19020de40c180e70512177c06b8c770b0603041fe80b307021fa40aa81fb209502ce39c80e703ce162c14485df01ae22944e180b28513035c07381fb106d02ce07380b305120a6c629427181ae093e2958285051a32c20f3c0d70d2506c63858dc282df02ac0a840d781ae039c13185df002a09c2002c98903020ce400240d784c603d41cb832b0b16529c0b781ad0e2a036401a803b0fd205d4846909b076642b2055c29b037e2c8407380150656177c349826328a500ae01582a108e20cac214402b80560cac0a8402b81ce00ac07d80f501de04b415e86310dea098c06b816f0bbe06c414c8c7f16aa379c148858319b208ac16e837b03ce02ac1278e410c9a15941fe844b16790a6607382630bbe05bc37a80d70c6203ec07a80ef05320a7c63b8b11186a160c11582dd06f6079c055824f18ea19342b285cd07fa112e408881d02aa112a0d8c12d091a0a7c5888c5f01ce00ac13185df057a162c31880f50646117428e81b112be0f9431d86992151)) (q (ReplayFast.packedGroup 6 0x6fc526415196ba00120a6cbe30ca62fb209ed1a525ee13649654125a34246ac1da91b4815b0fa409e8adc80bf016c9e14005800a017c0a8816f08d606d412d83610aae0a3c2bc4005800a15ca02fc1510a260a0c2bc402988221054846400582de11ac504827b02de11ac0ff8429033e01b41bd865f00d600a402f801f024a0534159843b0009017e00082c8805305bc235806b0052067c02f825b015a3a8416c834e833f05bc23580ad00be096c34a8229136656ac1a38353015a1984294855528d218820c9d50d1faa1b3a0a7c00308b104f622483e915e104d60048383045e47da04bc09708060f8a093c14f15e102f656e8099824e0d12028c0d5075233ca01fc03f015a04d404c403f8132000c09e805102ba162428d85a1032603342d6860129fe007401b80bd0a8e00fc0e441938a3605740c984f7270258220c9c099027a168428d8589000601440ae80cd017a040403685ad0c0200742a38497039205a61c789ea81330574079813d0132000431d8193027a026400084290d3204f404c80010dda000c0b4805127161b5c1ae8298832704f404c80010906000c028848f0a3207e4b0783c10ae210ac470960b08cd02660ae80f3013106369759321076a4daa09ec13d2a4a02b40c686ed08f106360ae80cd0b5a02b409e80510326123c28c8e91138e53fc27c81390a6a13040ef8e0b031a4aea0c9c099027a074c1ae825b038e0ac40ae80cd000602b4028806b00da067c14c811902f608d40ed834706f619944b180d3020a02043b3839f032608b4aa093d50f85076e15882e703e9074e06681df0559067e06680ad0eda0bac14c837b23025704367413d81c2146c0568135827a11e2097c639028e136a095d2ab07a24a4a075d295059e49fa070c38b02ba0c3203bc2472151014603b851b0b120574028812b00ee146c00180e10d09014609a807706e6146c2c4805102ba15b43ae874f0ea21694243812f03a603ac0cf95af041e00720e9c03b03a5067e24b813500ee146c0758ea5006a04fc142412f825e01da09ac0770a3616240ae812b00ee146c2c48ad501d61a142b68b8d00060f84035806d019a0e9409f860081d701dc28d800301c304d475a40778716014606680e1015a014404c86ed0d0a000c1ae829900a2038404c86ed0d0a54840ae800100ee236403ec20d063501de1a186590be21b3a028c0e100ee531c04c815d0a3253fc2a1853509f21c3c386848f00fa04e437c81f90986014470580010b9d01f637694951f6a03aa03bc519091e03840ae831b0f761c34387819f29fe14d42a181db03e601dc21481f9292a3ed437e82fb1b22130c12b93d7058201f429641f9815a23a414c41f381c205743dd831b0e1a1c3c28c819f29fe14d40ed8099000207cc158949103eb282c48541f39f6a0bec36741db8dda4fb41898076833f05742d6411fa7da037c20e848681c3146c0ae8204817b047ca19815d0a360ce42d684f90e1a08d405e82b10ec20a2c438836e817b047cabf83390a361804ac78589294e0ac41fa8001017a389cab940bd8eba146c2c4957f07f20004363814b01c204ec1f5911f017a03bc3728add02cb0c9c975413582ba146c2c483390b5a13d42a5854709f2047cabf8205026a08d4ac781c705c20b8ca72843d02ca0fe4000838106b5059619c80e302ca0c4402d820d042207ca0b2cee306a61d84325830a81bf1d7406f4161957a0c9c560412f8a2e16240ae812b91725822079c51b0409037e2b68494800303cc2408151000212040fc4001890211fc21084810cc2113c000812f090200042ab848101be198432d9541111e205c0b08575090219842b1844f07fa542c20f83b1010251c40cf812b068e0d2c13a86b9009904be12d85630aae05841fe927481e71204000855681bf120400086ed0afa11fc227812f0842158c1b5836d0e96223c40b950b02c1006e08089fa8003082406f94c7090211fc080810300360d340b291e303b200043c483ff0d7e03ae0ef809d84be4aea000c103069a037c104810102ca11fc00081db045601b4240801b04a6096c079844f0c9a0924a8689090cc20d3c4bd819301d6198469f825b03ea223444787cb102e0274450822684bf4a3c1da929c813b0274a85829b036a1baa0b2d02b02c9094e1b08209858e1204079825b01d6082427481b50ce103ce06f8481015a28245c940df8902040407986ed01be006c0ef87630a26251c87640df8902097c05681030cda0dec163825b020203cc23f801b00da0c941e382530d8a0d3c06f839d02a1097e24086ed01e6040408182c7003601b403580eb04be0d7c36288a106510d7e1bd8253067e55b410843298d721b0c1fb92bb073a13a212fc481058e096c376847f01e60404081801b00da0d3c194866d078e006c3b180dfa1da491c947825f01bd0d3e376813906521d8c8a6907e846356f425640f38202040c0794209850605420d0c39d253904be31083270841037e28483270c49030e3f68a3f0ee102b61ca95ab0186017c05640c388320262056c229013102860aa931a81370e74947409982de11aa04bc35f23d9024614a85a3064101863728a6480bf017c1e59187007d017e02f82310b1615bc04c812f29664e7404d809107ba137202fc05f02a20184504820880c3017c061846a80bf08c41b180a108d602b403083b907ae) (q (ReplayFast.packedGroup 6 0x12fc122816b1246059ca9b40e184ae043400982c7121a0dec0fb401b800209240df801b07260c249ff867e80d317c42c282cc80cf033401081f5020601b40178001049201ac147941304a6150429a853f00ce052c8f183c701fe01fc16e959b04a24f5c025816d0fd62e944fa824300d20f4c3d14067852a1abc997936f07664be2010c0cd00da01ac1a9802100ce00040178103282e531c10789b1049606fc12b825101c204360ea8c350502312a070c25118fe316413e8c4280cf0084070822707460d6c066806681e70c740dc93fa81c309a401040dd836a26d458640d5974206d458f4089a6ce4bc4117934c80ef06fc1074067841e4e040dc4021847a038406680dd053a019c1ce802080cf00040e392ab021a1abc9564021853a01b41a9806701e608f408180e1004204348f1825101aa0282010c29d01ba07fc033806d06a603cc11e81032b3601ac06d800101c201dc04480a10026381c0b78021044105be63a8c7717222c44329856307fa161c0b7829481130a4c63a8089162102866688cd5014230d206ec06d06a6019c079823d0206566c12f800101c206540ed80dc832b040c00080cd01ce071c08691e301fe08e4128804b06f903761ce8de718fe37e4050c2250141019e11e8103000203841a980cd01ce052c0e3819500264f8431d8077073a019c720837d01122d52033c0cd06a6038411e80010296071c0ca863b073a040c03b806d005e0a349f0801303fe1a6497280dd03220b848b6936902da4f5c97f94fd00ce4d9a0cac0cd06a6038411e8001029606540e3d29325060ed4303419586a6052c11e800101c20a741ce819525ca08941ef419586a6052c14e839d01c208f4081807700da00bc1468001038e07fc18383af18ea07345f1822503290ebe193841718f20a548678220838f071c6f8430781c20a74183835302960e7411e810300ee01b4017828d000207fc4fa82e10d02064416380dc860f4da41da931e85c31aa498d916d088e05b497f8be4853b076c11ec0e106a603341ad8227029614f41d181c903974a4c94f83ab250507260a581830459071e1938e40830705341ce80471c0d05360a692d725920f44972414d829a4c341da9340829b0eac1f3931a808f54d40a6874d060a02fc10f82190306076492a83ab008d060e00483ab2401053696b92c925d211046f08c770dca087c10c830523ea492ca9085c081c3071c070814d06b6060a0a6c14d01c2071c0c1c39d039205541f58c791bda0cb401f8d9e829b01b407081c706a603cc081959b073a053400083b3076e0f946f18b511bf2376414983fd19aa12240098e06829b0a7463d40f3871e123c0b6823281c3071c1a9806d00d60384000810301b6076c1ce80f3037e04340a68c8282df060c12f864d10da381c0e5848b0e721eaa0a6c2250432088492b85f50cb903ce0e3835301c2076c1ce810300da00bc00080f3051a0a540b7814d047a482c8bb85b90b7617e41838515044a4b2c84a932b047e1284298414d873a004c163833f1c0e0b840a681a5077646bc0b683ae87770894a8d43afa59642548af82a1832203720b7c3530206076c1ce80f300da0a841288021804211dc0b79611092605aa010c25f02720084ade42a1847a482c1509176847b08f461a8221843e089411040f3a3c6094411e8c35043e54ca002c0f30009047e08f800481bf037c002412382460012125c24b0009081e103800486f30de400243a9a7de0012048c09100090b7616e8004874b113400240a381460012094c12900090e7e1dd800487370ebc0024395881e0012102c20500090e3eb0480048717106c002401d803a0012119c233000901fe03f800486e72fcc002436f86e60012176c2ed00090db63ee800486d72bf40024185830a0012088c11100090d8e3db8004831f063c0024361a96e00120d1c1a30009073e0e780048217042c0024197832e00121afc79b000904c6098800486bb50cc002435b914a00120d3c1a700090d4e56a8004869f1a34002434d87f200121a5c39b00090d1643f800486871d6400243018602001213bc27700090ce642b80048653200c00243258a760012189c6f500090c362368004816b02d4002430bab1e0012173d57f00090b8e56b800485c3539c00242c9a9360012160d4a700090ab6ac98004855752cc002429ba84e00120d7c1af00090a66a418004851f1624002428b8b320012142c597000909ee28e800484eb146c002425f8ad2001212dc75d0009094e2c58004849311f4002423588f60012116c5ab000908ae2d480048453169c00242278b4a0012108c5a3000908262cf800483f3167400241f58b3600120f9c56f0009077e2b5800483b7116c00240e1800a071c56a88a50b4a15b40ef839d000a08bc0a585ab03b60c9c1f2872d0e4e37b4182931701c23caa0efc14b258e0e740e483ed03b70fac6eb41c987d637820e3c00515aa03340e381c9114a4a440a581d3845e49fa0e4c0050902040c0e4927f021a1dbc8f19297252a478411c825112d507260dd863b2529071e0028ad5019a01b41db83d30766071c240802f0206072431d9284839300141e9814b021a1dbc8f1959b047243a41288b3128fa05b4ac99609233606942688baa838f001406688a502964a020dfc2ab0026245a0cfca0901c505be002856911c1044e0db8c830226) (ReplayFast.packedGroup 6 0x1940e8821f0859019e035802f00a20c0400d8021051e504c2a2853f019a01b4275806500ce141c0e4406780420a3c01783e50749019604381ca808f01ac01780510616008429a82c703360c0400d828f2826028402380650556566c3b8807880cb00bc18580210a6a0b1c0cd8301003601ac14794130a7e033407e87fb049e01fc034807480a309fc9f0404780420a3c01783a50602006c035941300da1b2ca8283e5029900be00d806b00420a3ca0980cd00a2011c343806500ce00bc06786cb0126320a067d41301c9024e90c889d029a0884043402f80ce006c066805101fa01ac010828f2826019412780470d0e00bc00580750d9648640a680d1010d01d63438c830246014c2228de6805f011c343805101fa09cc017806d03e2482c2dc93ff07263b22017c06700360334028806b00420a3ca098065008e1a1c29a853f012605340438075044222743658747125656f40178df880eb01ac010828f2826006c0328051008e1a1c033809300ea0532049d2190d961d1c702406780ca011c34380cd00a203f400d806b00420a3ca0985350a7e01b40258069054e019c07f80a5012a174425c89892a6e3dc43b585250cc65562034c14d073a021a033c0470d0e014407e827300420a3c032801b00d6504c129853f00da019c0b3809300d1019e023868700a203f4139802104a602940344065808e1a1c066805101fa006c010828f04a601b403580650ede4864a7182a7014a02544e481a70016048444a827300ce56d40348d2880cf0a3c03380cf01a3087c03a40cf84a653cc0da82a880cf0a3c129806700d32e940da837101b9019e22f83cf00e90196066804700a203f400d806b00420a3ca09806700d201d4032800b043e021e04383b703a5021e94083b3252101960358021051e504c00d80cd00a203f4023806700d21a1c2a281d703b20194139824280eb0f9463d40698d0e15140e58069261a233c88584471a3e31dc139821f03b20022034c1cb0d0e08b414785450a6a14fc35580331bce31dc17f86c1043e060c49582310015019e00d806b00420a3ca0980cd00ea0084147804b0c76019600d822d00420a3c129853f00da1b04034892b010d011e00d822d00d60084147941304a614fc066806d00ca18ec36080470096019c495807500d2021e09c823280eb0e740e54067808e0084129828f003608b40288065019a18eca9a80fd0ede546415380d104e6002c5d2839d01ba084c920404780ca006c11680210a82094c14780510c761b0417f953500d6504c2a2853f00da381c023836b29c6382c4e4845f1bf60f949bb4047819a13ac086822d00d2011c0e54065803601ac010828f28260284066805101fa006c116806b00420a3ca09825300da019412d801301c64f5ca74917700ce0e4c4e289ed078e050c7c2804b0229019e79d8257010e057c0b4936c80cb006c116876100420a3c032806d04a601aca09801b02860f242c280cd10b202a2032c01b019a014407e808100420a3c2a285430a6a14fc036806b00ce033c04a809300ea08cc21381190272002c02584230e060e1c70385670f8601943d4825711263cec188815b0e91033e347801b00d600841479413045a1adc34f80cd00a203f412782530a8214fc03680e713d6059c09b826706d60efc1cf8f3b054e0c5c12b81690922057c025936d100e49a2033c01b00d600841479413045a1adc02882530a8a150c2a0853f019a01b471e93c32a46019c4f5816704ce0dac153825702d2057c9a4936d07a24c8a033c0cd00da02540498075046605b409c831b070e070a028c01b004201b4028806705fe033c116853f0d8228fc275810d84660ca409c8552819f01ac010828f2826033c08a81b516f62c8415783e5021904566f58dfb19060f940aa810d822a4c6a067c02100d60a3ca098253019a2fc46108c1317460cd41f281552525019e00d810500ce033c0358021051e504c071863b014203960f283e501ca4d0498d84410d563932072c699240d028605080e5268a0f4c98940e587060f4498f40a1a6d24ca41db934e80a3006c010805100da06140a5806b051e504c129863b028501e60a686810e8e074412088f107aa3402028c06d030a006c0a5806b00420a3ca09825302860bfc00d822d00da06140a5810500ce01e40358021051e504c12986c10e9a0c140e293b304ba01a4028406780360414116806b00420a3ca0982530a7e033403680e500ce0bfc05086c1147e0b74086874d060a07144c4878906563d848bb40a180ce006c010806b04a6041407289eb051e504c2a0853f019a01b40b3818508a6099c1c581690e2a4d24095839d0142117c912823b215905a638a934907060edc16d416785ba04340a1c14d00d30bf41f283eb04d9019e035801b00da019c03441238286014c10f954480d3008429f806d00d601a4086c137046501a6035801b019a01b403484b913120b24070c01306fe3d1a034c01b00420a3c066804b06d201a4009920b0c76027602982bc80d3006c1644067830a04dc17682c8805f0f546fa401b8042150429a801b020601b4017812302d1006e0ed801b019a00840fa8001049201ac14794130a6a381402580ff073a027200dc0010c76033401081f5020601b40178001049201ac14782530a8a150c2a0853f00ce06fca0480690036583407091771fd2)))) (q (q (ReplayFast.packedGroup 6 0x574436f82c713d6250c025807b004656e2075c27b0c9a009c12d828b041208442f886fb01d61b5204ec09d0287050c1f383ab2655050e96883d125e904360869166822b0f448d240ad84ea0b5a04ed35103c24c52031c115013a02b434087f500c502b6093817b041223cc031c115070a275c031809d0c76049c0bd80ad0422050c98795f9214203d4521827502aa177a0a1c14d076a050c848414da106050e07a8364826f4c5c9a983b525c1045604e812704ea177c1dc828b035602b403182110c76043e06b8115052102760938275024e05ec03b809c81d7043c24e95a0813b03ac0938211026e1a043a7827b00da05fcab182eb07360da404e413780261d8203bc2c72b0a1a02031c077024e0a2c1048003026a062415681ad00c616bc1cb94c909c504d61b7806882671a649b44127824e18ec093801b13ae121c03c80610fd1049e4eb86c50d8201e4091c3cd00fe1fa208cc3e526d9045634c8126821b456c1da915081ff424c1e890a881d71b0431d40e981ba177c0aa83e52619007600e807881bb041c1f68adc81b31b04116407980f2053205fc0d901f1024e04992ab07664a12034c0dd00d1024e1e683b5012500861478275004202fc11640d781ae05da072c7a30d521a9499340dd84160e2206ac1bb0d524bea044c0bd02760c9c04440d1817a04ec023829e819f123c1b9816d071d02fe1ae81df090d0226342804704aa4baa03fc08904ea01fc06e810b06c60a3c01089a1014d022613a807f01ba02fc085836301a20a3c0108089019e4b944d08046819f09d403f828f00421e2c1348275051e01fc06e82270746042c05f80d1019a13cc27a927f23e2483c32c816d24924b44175821502e1022613a807f01ba065c05f806106d6042c147836301a20334010803f002e01bcab989a106f2405c01c8181019e13c4134808901aa104405e40d580124a8492f91672bf204da063c92f018d033e085828f09e60194a9780ea80ff02fc06880cd04ea016402b805d00b620dc01f80cf00fe0a348d7931b034a110a067c629051a039406a81bb233e033c92440d5a35a495406a81a5043a2e3a072d27f03764a4a06ec0bf01a203341478275004213340728035007200dc01f8339030203fc074810d01ba477c21891e481d345148a1914904d206ec8a540dd85561334086862901ba132c27880e925061c8c94640e98c5210c483b83a1032228dc07493c721cd0436155810d09e249fc0919292821b043493f826925090436086826903fa0442086c2ab2556128ca3e8b7481ff09d406680e5006e060419c8035055600fc01c80bf01a20a3c01084cd01fe132c2788269022a04cc0868135023250ac09bc215161e2c5c17a84a326d904661c681190322128c8544135886204d40c88725215904d61118b17064e2c541a6869916390436155813504461cbc92582d1021a4bb209ac2ab25ee0d24138924c826704d4111813703764564099913a826f45bc89f813385ea04ca09ad17322820bd410a813394de2e3c0d98b0e822b0aac0998115226244e40dd9136822b50ac0c881148267418c83281bb20b90456099813523ee04548fe41358376128c91782f5168904ce90e9225022b0874086c2f5161d03fe0668037067200d4155803f007202fc068828f04ea008407f8121021a045490091330247128c09d4115851e09d401080cd01a200dc01f833901fe0484091913d042a04548ae83eb0231048e14782750042033405f80d1006a00e401b803f067203fc090810d043e04540c890930946046660d81b314ed04560668037067200d4155828f04ea00840db410d8556453c84091f12492064410a81b681ff033401b8339006a0aac01f8039017e03441478275004203ac123872f22ba48040c88223036d03ae965931b22be42542518191162e0cb45a240e5851e09d4010806e81bb49fc94992950862451206ac8612359034614782750042097c247891d141d02fe1478275004202fc48e918c817f139c167828f04ea0084050803b019a02fc90191e1007e005c9e0806f02a6231422a805b23064744067c1a5043a033a05fc0bf07620a3c13a80210142033407592930076005c9e0806f0706231422a90e500b64a448cb81a524760adc10b907501d2293205fc2cf051e09d401080a1007602fc01f8017278201bc46284552202016c8d781a524ae0854067c2f3171d02fe39782cf051e09d401080a100764c6c42c872b2641028601d91ea8133086419b407f89f21854147892480f301fc1c1807880ff01fc1db822f259501fe03f92d8802f003c00b806e81274a0c1e9927e810f0ed41d9936e80ff0ecc9874079829a0f4c0dd92c6803b09a41478275021613cc00e863d051e09d4085814709e5007613a815d0216007203ac3ef020e2bc2033c48f06e5018613a82e7045a0e8c0ef806705ce0a6c03a806104ea08b4085817902da063ca7289a1051e09d401082e703be0d8c03f8079291901fe147827500420b9c0ef83a305360d8c56e813b007a011c0b240798132115c06b407584ea033419c8601051e00841b180ab00d3062c1c440678d82519a030c045279100f601e80610275011e1f5813a805f02fc06a89e10dca118a00dc06b019a008429f8535051e504c00d822d005e0b1c185830103360144033804709be01a41a7813300fd01a60a68069026a) (q (ReplayFast.packedGroup 6 0x7ac0258f3f00160c8c0de844b0846077418783751ada35bc6ba857f17890146028827504f6007c3f483e707560ec4000800300c60c847e6817f00d605ec0ba806d0d624a5403091af1c820e7408486cf18ea00c412d821f04320ccc04e920324ae35a4a9085f91acd018e02882750fd20eac0bf817500c63c5c8cb839d18ea087c10c918303b24642031c17f02f609ec13a80870b7a16e42f58f6100c6022c0bf863b00da05d40bd806b04f609d464880e7063611844ac815101be09641c9804b038a001c4e289632209022e6af88ff1b660cc4374929880c70bc4090871700c5021e0bf81750c72051c09786191b6a018e03182f705e6496a031c5e32475014613a827b003e1fa41d5841108260c9c84b817501fa46c4156833b2205007e13d827502fe05ec3f480510c76018c1f383ab252a0e741d88061003e4cb4a8387212655007e1f383ab07620004a7493290d5637d400f84a729ca0272028c05102f617ec13a87e900da05d40bf83e7075619bc33586732ac6021c94a9203073a087c641408784f609d4097874d028e0cac02581c508be4cea028c3ab04f609d400b805108920fb4193817f00d60d0403881a1051101c60008a872a9e1b32028c01704ea01443f4806387ce0eac9974051802e05fc1d58275150e06846ef401380c6004c0008051064253ac3a3406380020b3c3a3803b07921a7c9eb40138d620004009868500a21d1c357806302fe05d40ff91b5033a05c40d2893f205e4432028c69f0c75004e13a80130d3e05fc035817b03fe014431d920b009602b4358800100a602c48b3406380021ac49a8406180c20f441f3914e80c3457c1d59154809f0f44969403781824c8a010d16507a245aa00fc01f0c76008200fc001003609d43f480230076052c3f683c9003e068a010c001003609d43f48023004205ec0ba80fd055a00dc19289ed014614fc4ed80ad0e2a06c44dc4037803609d41a08e41064e013c2348036809f006c13a83411c820c9c000804f061600de05692f8804300040828057004600840f9812905564f8411580370186013a010c0010046073c010806d00c2068c1e240618682006c098817b00020db4720832706920b2c0be8e04809f1a141bb809c803f18ec00081cf0036007c1b585f70b7216f405b879e803f00d407e863b0002008c00d8ce31c82013c1d1801f2a8e0ea49f68361027e36540d78341015a046c08e832722a9013e00080fd0046338c72093d700c2013c0008023003605fc2dc85bd016e08340ba868502923b22030c00101fa18ec0118ce31c824f5c2dc85bd003602740278ec92c1a02dc0ba82a306ed013e000802304e61de46a580611a81013607f909e805b04ac94f40278882080a008c25f03be338a000c06303b60002006d33526020ecc9ba40018246006c00080d5001a084407281010422092404883c300020354081804d002242d497c932f224608fc20b802d009e040c10890b501ce04048918071011e1e0c3c6800d049205d48e181a5018a0a1c5ca4001800209240df820f049202441e1864d004e049c00081bf002e035408180e7270e42d497c932f0202021c203912303f20a14038844704ca013c064878f295e1e1440283d9099a022c33f85cb0c8621bc272871113ed022e08180d50492005c85a8101224601c404883c325f200b40738237011606440bd917481ab092404883c3001a000406a8017037e049c10786a902a5049e12480012976004ca7e40d581aa0134357800c81ab0034357800d024e084406a89f4824f1aa49c840e5824e4e0a048c00d00024f5c04881db024e03942dc8165270e4e349c181ff0fee083c97c932f0202021c891844704ea05d460591c282cb0034354800d00024f5c04881db024e16e49c887f7041e054e98283b52671049e35786a5270d024600093d70b7200341248211002e083c0a5863b012227d2072c00127ae16e400682490c76049c108801713ea083c0a5809181221a9435780e507664bca093c153024e07e400d41538b7216f41478710824f16f42dc8229016f09d438840118002067a006c0b70206092400d806304ea0f0c1e285bd0b76004424d800c816f076c12480011c82040c00d82110202018c13a817b00da05d4035834105560a9416b8432801f0a3c12f848f10dd003614281f9001e003400184092ac1007e008801f0026551c05b406384f6006a030c3ed08b9008e13d822c802f005c0ba8126802f049c14582090422018c360825b13ae018413d802302a6005a0aec27b005600f205fc3b900f602fa0adc0bf260e4e241f39360802f05ec0bf83b904f6005c80b815b29e2554412b802b14f5056e04e815b29be0bac0b8825504ae06b416083971725056e0d5904d0079054e32680270be21bec0a6c6d5002e5682075c795282501ee16080688047049c10880610fd2049c13d8063042201844eb86b704b61b040bf817b00da03ac04e802311da0bac25f876d05d21c5415a814c804701ac0bd817f04220184326802704b60a2c10480230e2a16140a9871104ee172cae889eb128601ec1264153998a188c16387bb0eda012a011c06b02f605fc13d821100c21adc12d86c105160824011814d07363fa40b882c705564e7412b8cc501fa171c228820c829b01b403582eb2b8212fc18c8a7d0eda189c1a885c9135e2e4a011c06b00c2) (ReplayFast.packedGroup 6 0x35a00bc27b04ea012c0048017005e05fc2ef8175077201ac01486e1017e052c27f807b011901f603e83d1075604f203ed2d307ce4cb203dc07b25a64a6c20880fb073a2af203dc3d107561cc47dd928d23523ef41ce80fb10f221ec26b84d515822b74414863e805309d413d83b902fe05d4035814b005202fc232402984f6052c0ba827507720574160802b005101ae0a583db01662a1ca90815b00520fc405e80f7055a0e147a1402995ba03e401e808d055a0e14014404b84ea1fa402582750012177c0ba83b904f61a7c035807104a60ab411581df029603741c280bf217e4cfc98580f7074e295a038c27500db0ee4034406b84ea0024030c3b900f61c5202ac143007a041c06b404b801209d41dc85df0fd205d4025805384a611d4028c1fb0559012e02a9318805f09d400483b90746096c115802784a601a2004c27b04ea0004003817f02ea05ec0368081029600bc013806b07460b8cac280090326012c15e8053077a3244237812f00c201c2004c00105c6009c0a580e10752023c15895630e2a00240288053013101460008071004e052c30c821f1936057c3cb8051064e31e2038c715254e1e5c22f406b84ea00bc013827b000202040a5817f000e01ac03e807119224aa4030c8fb00c101c60109425013901ae017827b000202040a5817f00da05ec0038275032601ac0048c9126ca1a1404a92a8805f09ec0008081029605fc0bd8175000e09d412d809101fa00bc342806b150e075c648809b001601c46cb8095254a4664506885e812b1c8404a916880d71fa4035409b83ae324400592a722d602561ce806280d71a140008021013a0e74476402f82ea024407e82ad0102005c12d827b0002052c0bf806d00d605ec0038275061601f417583ad01361fa401086cb013a0254395802f026e24fc2c2861b0cb9026e175801f23020acc16c4095812a008203ec17502fe001c000827b04ea54843a683db29da008409b839d08be0a8c03e40918102005c145820904b609ec000814b02fe01b4035817b02ea000c00382750122026ca90874d07b653b401086cb026e0e74056845e8137000417582ef276607bc12e85850fd2008409b80958e420272048c2ab04f600040a5800704ea1a1402581c5061a45a415090a4810305fc036806b02f605d4003800104f609d427f81df0eea17ec048825b0102175c00480950d0a012c38181c500e2381c6b68d6f1ad6108c7f88ff50ac20664a31409580da05ec0ba817f000209ec175885906da151c202953713d502060bd85fb04ea1fa4036806b02ea05fc003800104f603f404a85d1010212e4a9b843b0a8e12641a3838b08a2032c77182eb0656095c38a88970133057c09b408181fa02040bf8007000209ec13a868500960714905832309c24a92048c5fb000e000413d8275064a068c29f81e30ba2276ca9b87150d0a012c0e2845f26c1023e0f383a881170d8c1dc408782aa1df2030d309267a0eac9b1405f824a018402f919e80e3031cb09404180820114155406187ce0eac8d7405f822a049202ac15501ad013e030810c8043008414b402780ba01c2010c09107560f9c94a401f85d20bac1bd9180800f09d413d801f02fe001c01082cf150e013c0bd81750242280402a845f004e54d404d402782be0cd48ca927f251248e414182f909b2009a02ac2cf251a0e74028c69f01ce01442fe86130c2a4c0c969925300aa098404c40518c7252d42f780511ec2021a027c63b0043001c0bf827b04ea01ac0bd806d009e139c0a5885909f6515c2fd82eb0b721c5c025950304ae17ec00080b108be00848b9404f84ea1fa40bf8007003e09d4047871508be013c97b4007811605fc003801f04f609d4000809f28ae01ac0bd817500da02cc0488061011e017c29b853d0746077c10489db0d9e1b342e789eb0d06028c18c83570c360c6a02fc27504f605d4036817b00d6000402f853f0a8a0a2c4ed86cf0d9a173c4f580a306ae548c18d40a38002171415c8e3d13fe0e4c4b1826b2ba20c0c18f80630015017e000806d00d6515c001830f0456028c00b86cb015a017c15d80b7291e484c4f540b78a961b7436c8e3d08c209e202fc3172a46017c18d40ad8002041406d821b205e15445fa831a8147000439d917701460db42a3840513b627aa051c06b000203f42e8800b05763a04031409f8b7616e4045800702fe007c000827b04ea05ec0ba83db013e052c2f986cb0d3a16140ac409f80c2023c048809f07a21c942c292d2813f000404f85f10bf21b2c8fb8ab50a4e04f463d409f8b7a000497a809f0bea1b2c367952304b611843b688ec813f47dc175806281234a141e8927e811f12ec1ce83d12509022e0bf8007003e09ec13a82cf02f605d409785eb1ec217bc0288087073605446488460810f23b48ab91fb2516018e10f82c318bd01461d1825b0779001e31d817f000e004e13d803b0fda21640a584e704ea05ec27d85fb05d6012c0098d951bce2d541a08df9023a055449b400785820bc40bf801f04ea039c0bd81750166001c07e82ab05ae4a149658349073a2d440aa8b4c800f001c1e88163233e06948774007a50a469487a839d034a2524003401f80020ec400f805106d60fec21c809f012a24ac47e843f2c36020413d8275000201ac0bd817501fa27ac15681172a6e276c1a883590026))) (q (ReplayFast.packedGroup 6 0xf5400181890002077c23a8313028202ec00583fb0aa20b5400c400b87aa021a003c005051e0ee40134005803600060ba8001003a0014004827504220dbc2ef87e90c76002a000c009003605fc31d801302f609ec13a8007000200743f4802100be0e7400f8023059631ec0078ded25b20a4c5a8832719aa57e40528dd8804700040038275001218ec3f48021073a007c0118be518ee051414382930666367468f8cd1029e35aa011c0010819007e0048c7f1bce37e41128290803b00240298001003607fc13a817f0c761fa47028013073a0082002c01f000a094c23a4005800a0072005c009021e01d406b4005803e001400480010036001c50481cf02f605fc31d80130046077c0698437086a1fa419280fd113a013c010853f00160e74a9b806280470004004863b00465614012401f803e006c003817f0002002431d879707e6090c071934e8047000400480230f2e00a40f9830b12a201dc34288ed03da4d62014c001001218ec012c2d726a9007e028801d872a01a200bc699023100463b08228801f0e942ef400d80120004243400980120044000800f0bbe004400e82350ede007c0068011003a1b0c0078001077208d40968381019a005c2f48251067e18e429981d6803f02ac006c3e5001e004400e8a870d861b1c00083b9046a2b7400092ef001a0e043c3401d801e1fa40088001001e177c00e800f002200041dc80d707ca0554053931a803b0b0400882350002003c0428715067a007401d83c70bee0334054401d818200dc96981bb265900460668010803302fc9914011801e1fa4008801e802f18642f486388023005c00780090036177c00e801923c60374008876f0076052c1e3806f009217dc02c805b1d6e025c1c882c5154a0fc46c04011801200441f2876f00360374026803b2782093c0768a748033007400b800f0012006c1dc801103be0a6400c8113003600ec9e0824f00de016c2ef802507ca006c026931b01da0554571402587a20e0c92a821d2525006601d8018803b002400d80a0802f003c004801b07720044116810b032e096c00b836d003a06041b98059003e2a1c079401f801e002400d83b90022065c1b6801d1d2a00e40858373045a096c03c80e900ca0cac044808515bd007600d957302da017402b80e9055a035a00bc009002e28ec022948d003300240cb822d00220b3c27586c1285d005e00d803b1d290046004800f00360ee400b801900f2004414c85df1e02093c06b83e502aa4c3407880cd15960e740164019806a0064a71801d03be03644958226803b00d4007801b0772007200cc035001e006c1dc8019003b1e540374019801e32441a18017001e006c1dc822d032e1b042ef95351e02279400e84ab0176006400d8920803b006c06b83e5006500668308272802f003c00d83b9002e006c0579412802f003c00d83b9002e50fc543912e802f006c075400f851e09d41a6801704ea006c00c818703e6022c1b38207069e0104212800e8033005c0a582751366006c034401784ea0a3c1a2801d002e08d4014803f04ea006c00c952100fe03340498025073a2b74560832707d64b94392921b0181006600e8017046a00a413a801b051e01fc1e6801f0d8a0dbc012802b02ae20dc1a58019035a0cfc0f44019879a0062015c01b008e00f40c6401f84ea005c11a802900360e54102815701a1007600b8235005200fc13a801b0d8e0e5413482050222055c0b681730c2a1c4c147834504d2044432c801b0db6007c0444017802e09d4134801c802f09d400b8078805309d414780cf068a09d4033813904be123c26081c1041d00961e680f501de0a341a58019848e09ba00bc3cd00fd002613a80170fd209ec11a814b050a084400485df02ea0ee400c81ad017a04ec06b832702aa4b5200cc00904ea01841a38351004a09d400b87e903f208440bf817b001209ec01480190d8600ac502811f0cd21c04313962705c900ae1a3835104f629f417d85dc80330d1c012801904ea005c11a821102fe05d4004802f279600aa017c6c903f60ab41cc8201063500a600c8275002e08d41088009077200bc19f8028805f0d5400b85c5131a08d40fc8285042205fc004814d0bb900ae1dc8029810602fc85f402584ea005c11a80090772009404180b4804b005c35c8009046a0afc00c8275042205fc0bd817504f60b8c128833f2c4e00942ee868505a60b7c53e87891c79009638a861b0e221b6c18a4019802e08d4004827507720e0200bc2750fd200a413d803b065e00240258017051608240ba8071058211d4156801900ae0154419802480530024017804b002e00a4015827502fe05d401886c1087200d4531831b00aa0ab4036405580ae01ca018c5df017e01f2015c275077209eca5087150b0a0b04a2b93f100aa09d46484029805e05fc0bd827500120ee413d802929421c542c282c128ae4fc4648806a8053005c0178275001205fc13d80bf254e00a4a5e82cf00f500a613a817f017e09ec3f48175236e05ec8b58109254e102c970813700621d349b040178012005c014802a80f71d4c9a9402b84f6052c0bf827504f602fc95392e100560e740b04029802e09ec01782750012177c1dc94a10e2a161416093f1005205540ae931480d7013c010809d02761cac25392d8802f002406e8017005309d438a82c10772) (q (ReplayFast.packedGroup 2 0x2e407c871515d618ec00b400f800e002400081df0021000e002800b15d2000c004800500022bc4131804301c618ec1f581328017001409a4003800600145758a67000a00540c540038002000c004800501c6010c5758ae915c60f540aa87e9263d000e002839703522b8c0048007000a2bac0aa807515d2) (ReplayFast.packedGroup 0 0x58085000e0024000835f001a0014004800f0016000c0008af10582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36991 : (runProg 6 (evenMask 217) (s36991,get4 s36991 0) p36991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h68 h76 h80 h84 h88 h96 h100 h103 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R Z6628 u64 64),(R u1 Z3 1)⟩,⟨Z960,(R Z4644 u103 103),Z7532,Z960⟩,⟨(R u45 Z1880 45),Z5280,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),(R (R (R Z5746 u63 63) u96 96) u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3864,Z6992,Z247⟩,⟨(R u24 Z1205 24),Z4801,Z7689,(R u24 Z1205 24)⟩,⟨Z2076,(R (R Z5371 u84 84) u96 96),Z2076,Z2076⟩,⟨Z2784,Z6050,Z2784,Z2784⟩⟩,⟨⟨(R u68 Z386 68),Z4196,Z7139,(R u68 Z386 68)⟩,⟨Z1385,(R Z5065 u103 103),(R Z7762 u64 64),Z1385⟩,⟨Z2243,Z5495,Z2243,Z2243⟩,⟨(R Z2996 u124 124),Z6210,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4392 u103 103),Z7310,(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5186 u63 63) u127 127),Z7835,(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z5617 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,Z6494,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R Z6672 u64 64),(R u65 Z29 65)⟩,⟨(R u24 Z1002 24),Z4693,Z7548,(R u24 Z1002 24)⟩,⟨Z1949,(R (R Z5302 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u113 Z2615 113),(R Z5775 u100 100),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z3984,Z7010,Z287⟩,⟨(R u24 Z1221 24),(R Z4827 u96 96),Z7706,(R u24 Z1221 24)⟩,⟨Z2150,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z2150,Z2150⟩,⟨Z2841,Z6086,Z2841,Z2841⟩⟩,⟨⟨(R Z483 u12 12),Z4232,Z7161,(R Z483 u12 12)⟩,⟨Z1413,(R (R (R Z5087 u63 63) u84 84) u127 127),Z7779,Z1413⟩,⟨(R u45 Z2297 45),(R Z5535 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3056 60),Z6268,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z722,Z4464,Z7354,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5206 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,(R Z5658 u96 96),Z2475,Z2475⟩,⟨Z3452,Z6535,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z6705 u64 64),(R u65 Z68 65)⟩,⟨Z1114,Z4759,Z7584,Z1114⟩,⟨Z1983,(R Z5322 u84 84),Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R (R Z5813 u63 63) u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z4030,Z7039,Z310⟩,⟨Z1315,(R Z4852 u96 96),Z7730,Z1315⟩,⟨Z2183,(R Z5432 u96 96),Z2183,Z2183⟩,⟨Z2877,Z6131,Z2877,Z2877⟩⟩,⟨⟨Z512,(R (R Z4274 u84 84) u100 100),Z7221,Z512⟩,⟨(R u29 Z1477 29),(R (R Z5126 u63 63) u127 127),Z7797,(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z5562 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6368,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4532 u96 96),Z7386,(R u16 Z792 16)⟩,⟨Z1756,Z5233,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R (R Z5701 u63 63) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z6566 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z6951,(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),Z4779,Z7609,(R u24 Z1155 24)⟩,⟨Z2039,(R (R Z5342 u84 84) u100 100),Z2039,Z2039⟩,⟨Z2764,(R (R Z5849 u63 63) u127 127),Z2764,Z2764⟩⟩,⟨⟨(R Z350 u103 103),Z4156,Z7100,(R Z350 u103 103)⟩,⟨Z1352,(R Z4881 u103 103),Z7746,Z1352⟩,⟨Z2213,(R (R Z5465 u100 100) u103 103),Z2213,Z2213⟩,⟨Z2946,Z6164,Z2946,Z2946⟩⟩,⟨⟨Z551,(R Z4340 u103 103),Z7260,Z551⟩,⟨(R u93 Z1497 93),(R (R (R Z5156 u63 63) u100 100) u127 127),Z7815,(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z5590 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),Z6414,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z905,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7513,Z905⟩,⟨(R Z1815 u100 100),(R (R Z5258 u96 96) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2528 49),(R (R Z5725 u96 96) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,Z6602,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z6636,(R u1 Z15 1)⟩,⟨Z981,Z4655,Z7536,Z981⟩,⟨(R Z1920 u103 103),(R Z5285 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z5753 u100 100) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3874,Z6996,Z267⟩,⟨(R u24 Z1209 24),Z4806,Z7693,(R u24 Z1209 24)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5375 u84 84) u100 100),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2797,Z6062,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R Z7144 u64 64),(R u1 Z408 1)⟩,⟨Z1394,(R (R Z5072 u63 63) u127 127),(R Z7767 u64 64),Z1394⟩,⟨(R u60 Z2248 60),(R (R Z5502 u63 63) u127 127),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3007 60),(R Z6232 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4406,Z7314,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5193 u84 84),Z7840,(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z5633,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3376,Z6502,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z6680,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R (R Z4707 u63 63) u127 127),Z7552,(R u29 Z1044 29)⟩,⟨Z1960,Z5308,Z1960,Z1960⟩,⟨Z2628,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2628,Z2628⟩⟩,⟨⟨Z291,Z3999,Z7016,Z291⟩,⟨(R u24 Z1226 24),Z4833,(R Z7711 u64 64),(R u24 Z1226 24)⟩,⟨Z2157,(R (R (R Z5407 u63 63) u84 84) u127 127),Z2157,Z2157⟩,⟨(R u24 Z2847 24),Z6094,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z491,Z4238,(R Z7169 u64 64),Z491⟩,⟨Z1418,Z5093,Z7783,Z1418⟩,⟨(R u45 Z2302 45),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3066 60),Z6276,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4490,Z7360,(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5211 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2485 u80 80),(R (R Z5664 u100 100) u103 103),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3458,Z6542,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z6891,Z88⟩,⟨Z1139,Z4766,Z7588,Z1139⟩,⟨Z1998,(R Z5328 u84 84),Z1998,Z1998⟩,⟨(R u113 Z2726 113),(R Z5828 u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z323,(R (R Z4046 u63 63) u127 127),Z7061,Z323⟩,⟨Z1327,(R Z4857 u96 96),Z7734,Z1327⟩,⟨Z2187,(R (R Z5442 u63 63) u127 127),Z2187,Z2187⟩,⟨(R Z2888 u88 88),Z6138,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4294 u84 84),Z7241,(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5138 u96 96) u100 100),Z7801,(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5567,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),Z6380,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R Z4538 u96 96),Z7395,(R u16 (R Z799 u12 12) 16)⟩,⟨(R Z1762 u100 100),Z5238,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2514 113),(R (R (R Z5709 u96 96) u100 100) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z6574,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z6958 u64 64),(R u65 Z130 65)⟩,⟨Z1186,(R Z4784 u84 84),Z7616,Z1186⟩,⟨Z2044,(R (R Z5352 u84 84) u96 96),Z2044,Z2044⟩,⟨Z2771,(R (R Z5859 u63 63) u127 127),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z355 16),Z4168,Z7122,(R u16 Z355 16)⟩,⟨Z1356,(R (R Z4888 u63 63) u127 127),Z7750,Z1356⟩,⟨Z2223,(R Z5473 u103 103),Z2223,Z2223⟩,⟨(R u60 Z2962 60),Z6178,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z557,Z4352,Z7269,Z557⟩,⟨(R u29 Z1502 29),(R (R Z5164 u63 63) u127 127),Z7819,(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z5599 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6422,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z927,(R Z4592 u103 103),Z7517,Z927⟩,⟨Z1821,(R Z5262 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R (R Z5730 u96 96) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3581,Z6610,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R Z6652 u64 64),(R u65 Z21 65)⟩,⟨Z988,Z4668,Z7540,Z988⟩,⟨Z1936,(R Z5290 u103 103),Z1936,Z1936⟩,⟨(R u49 Z2591 49),(R (R Z5762 u100 100) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z3878,Z7001,Z275⟩,⟨(R u24 Z1213 24),Z4814,Z7697,(R u24 Z1213 24)⟩,⟨(R u109 Z2115 109),(R (R Z5382 u84 84) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z6070,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4219,Z7150,(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5077 u84 84) u96 96),Z7771,Z1404⟩,⟨(R u60 Z2256 60),(R Z5521 u96 96),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6252,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4426 u96 96),Z7323,(R u16 Z682 16)⟩,⟨(R u29 Z1565 29),(R (R Z5197 u84 84) u96 96),(R Z7845 u64 64),(R u29 Z1565 29)⟩,⟨(R u16 Z2442 16),Z5645,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3385,Z6512,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z6684,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R (R Z4731 u63 63) u127 127),(R Z7556 u64 64),(R u93 Z1082 93)⟩,⟨Z1967,(R Z5314 u84 84),Z1967,Z1967⟩,⟨Z2651,(R Z5792 u103 103),Z2651,Z2651⟩⟩,⟨⟨Z295,(R Z4012 u100 100),Z7022,Z295⟩,⟨(R u93 Z1281 93),(R Z4838 u96 96),Z7716,(R u93 Z1281 93)⟩,⟨Z2161,(R (R (R Z5414 u63 63) u84 84) u127 127),Z2161,Z2161⟩,⟨(R u24 Z2856 24),Z6106,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4251 u63 63) u127 127),Z7205,(R u76 Z497 76)⟩,⟨(R u60 Z1426 60),(R (R Z5101 u63 63) u127 127),Z7787,(R u60 Z1426 60)⟩,⟨(R u45 Z2308 45),(R Z5546 u100 100),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6286,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z776,(R Z4518 u96 96),Z7365,Z776⟩,⟨Z1712,(R (R Z5221 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2493 49),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3471,Z6550,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,Z6895,(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z4770,Z7593,(R Z1144 u88 88)⟩,⟨Z2031,(R (R Z5332 u84 84) u103 103),Z2031,Z2031⟩,⟨Z2744,Z5838,Z2744,Z2744⟩⟩,⟨⟨Z331,Z4124,Z7086,Z331⟩,⟨Z1337,(R Z4861 u100 100),Z7738,Z1337⟩,⟨Z2198,(R (R Z5456 u96 96) u103 103),Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6146,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z542 76),Z4318,Z7249,(R u76 Z542 76)⟩,⟨(R u93 Z1489 93),(R Z5142 u96 96),Z7805,(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5573,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3197,Z6388,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4550 u63 63) u96 96) u127 127),Z7492,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z5245,Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R (R Z5715 u96 96) u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,Z6582,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3824,Z6966,(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R (R Z4788 u84 84) u96 96),Z7621,(R Z1196 u88 88)⟩,⟨Z2049,(R (R (R Z5362 u63 63) u84 84) u127 127),Z2049,Z2049⟩,⟨Z2775,(R (R Z5868 u63 63) u127 127),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z362 16),Z4176,Z7129,(R u16 Z362 16)⟩,⟨Z1360,(R (R Z4900 u63 63) u127 127),Z7754,Z1360⟩,⟨Z2235,Z5479,Z2235,Z2235⟩,⟨Z2982,Z6192,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4366 u63 63) u127 127),Z7278,(R u76 Z595 76)⟩,⟨(R u29 Z1506 29),Z5173,Z7823,(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z5603 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,Z6430,Z3320,Z3320⟩⟩,⟨⟨(R Z933 u84 84),Z4608,Z7522,(R Z933 u84 84)⟩,⟨Z1829,(R (R (R Z5267 u63 63) u96 96) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z5734 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,Z6617,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,Z6660,(R u65 Z25 65)⟩,⟨(R u24 Z994 24),Z4676,Z7544,(R u24 Z994 24)⟩,⟨Z1945,Z5296,Z1945,Z1945⟩,⟨(R u113 Z2605 113),(R Z5768 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3946,Z7006,Z282⟩,⟨(R u24 Z1217 24),Z4821,Z7702,(R u24 Z1217 24)⟩,⟨(R u109 Z2128 109),(R Z5388 u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6078,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R Z4224 u103 103),Z7156,Z459⟩,⟨Z1409,(R Z5082 u84 84),(R Z7775 u64 64),Z1409⟩,⟨(R u76 Z2272 76),(R (R Z5531 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6260,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4442,Z7345,(R Z718 u80 80)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5201 u84 84),(R Z7851 u64 64),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2467,(R (R Z5653 u96 96) u100 100),Z2467,Z2467⟩,⟨Z3417,Z6524,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3722,Z6696,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1096 24),Z4753,Z7578,(R u24 Z1096 24)⟩,⟨Z1973,(R Z5318 u84 84),Z1973,Z1973⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z5801 u63 63) u127 127),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z299,(R Z4020 u103 103),Z7029,Z299⟩,⟨(R u93 Z1293 93),(R (R Z4848 u63 63) u127 127),Z7721,(R u93 Z1293 93)⟩,⟨Z2176,Z5425,Z2176,Z2176⟩,⟨Z2869,Z6120,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z501 76),(R Z4258 u84 84),Z7209,(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),(R (R Z5114 u63 63) u127 127),(R Z7793 u64 64),(R u76 Z1442 76)⟩,⟨(R u109 Z2315 109),(R (R Z5558 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6360,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4524 u96 96) u103 103),Z7377,(R u16 Z785 16)⟩,⟨Z1735,Z5226,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z6560,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3765,Z6918,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1148,Z4775,Z7600,Z1148⟩,⟨Z2035,(R Z5336 u84 84),Z2035,Z2035⟩,⟨Z2753,Z5843,Z2753,Z2753⟩⟩,⟨⟨Z343,Z4134,Z7091,Z343⟩,⟨Z1347,(R Z4866 u100 100),Z7742,Z1347⟩,⟨Z2209,(R Z5460 u96 96),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6155,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4332 u100 100),Z7255,(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z5147 u63 63) u96 96) u127 127),Z7809,(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R Z5580 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,Z6406,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4557 u100 100) u103 103),Z7497,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1791,Z5251,Z1791,Z1791⟩,⟨(R u49 Z2523 49),(R Z5719 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3566,Z6592,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3858,Z6986,(R u65 Z232 65)⟩,⟨Z1200,(R Z4794 u84 84),Z7630,Z1200⟩,⟨Z2056,(R (R Z5366 u84 84) u96 96),Z2056,Z2056⟩,⟨Z2780,Z6034,Z2780,Z2780⟩⟩,⟨⟨(R u24 Z369 24),(R Z4190 u84 84),Z7133,(R u24 Z369 24)⟩,⟨Z1380,Z5059,(R Z7758 u64 64),Z1380⟩,⟨Z2239,Z5489,Z2239,Z2239⟩,⟨Z2992,Z6200,Z2992,Z2992⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4378 u96 96),(R Z7286 u64 64),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u29 Z1510 29),Z5179,Z7830,(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),(R Z5608 u100 100),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,Z6440,Z3328,Z3328⟩⟩,⟨⟨Z954,(R Z4630 u103 103),Z7527,Z954⟩,⟨Z1839,(R Z5273 u100 100),Z1839,Z1839⟩,⟨(R u113 Z2557 113),(R Z5739 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,Z6622,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z6630,(R u1 Z4 1)⟩,⟨Z962,(R (R (R Z4647 u63 63) u103 103) u127 127),Z7533,Z962⟩,⟨(R u109 Z1905 109),Z5281,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),(R Z5748 u96 96),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z261,Z3866,Z6993,Z261⟩,⟨(R u24 Z1206 24),(R Z4802 u96 96),Z7690,(R u24 Z1206 24)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R (R (R Z5372 u63 63) u84 84) u96 96) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2785,Z6052,Z2785,Z2785⟩⟩,⟨⟨(R u68 Z392 68),Z4198,Z7140,(R u68 Z392 68)⟩,⟨Z1388,Z5066,Z7764,Z1388⟩,⟨Z2244,(R (R Z5498 u63 63) u127 127),Z2244,Z2244⟩,⟨(R Z2998 u124 124),Z6212,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4396,Z7311,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5188,(R Z7836 u64 64),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),(R (R Z5624 u63 63) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3372,Z6496,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z6674,(R u65 Z31 65)⟩,⟨Z1004,Z4694,Z7549,Z1004⟩,⟨Z1950,Z5303,Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z288,Z3991,Z7011,Z288⟩,⟨(R u24 Z1222 24),(R Z4828 u100 100),Z7708,(R u24 Z1222 24)⟩,⟨Z2151,(R Z5399 u84 84),Z2151,Z2151⟩,⟨Z2843,Z6089,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z486 76),Z4234,(R Z7162 u64 64),(R u76 Z486 76)⟩,⟨Z1414,Z5088,Z7780,Z1414⟩,⟨(R u45 Z2298 45),(R Z5537 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3060 60),Z6270,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z724,(R (R Z4467 u63 63) u127 127),Z7355,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R Z5659 u96 96),Z2478,Z2478⟩,⟨Z3454,Z6536,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z6708 u64 64),(R u65 Z69 65)⟩,⟨Z1120,(R Z4760 u103 103),Z7585,Z1120⟩,⟨Z1984,(R Z5323 u84 84),Z1984,Z1984⟩,⟨(R u113 Z2713 113),(R (R Z5816 u63 63) u127 127),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z4031,Z7054,Z320⟩,⟨Z1321,(R Z4853 u96 96),(R Z7731 u64 64),Z1321⟩,⟨Z2184,Z5434,Z2184,Z2184⟩,⟨Z2878,Z6132,Z2878,Z2878⟩⟩,⟨⟨Z530,(R (R Z4276 u84 84) u100 100),Z7238,Z530⟩,⟨(R u29 Z1479 29),(R Z5127 u96 96),Z7798,(R u29 Z1479 29)⟩,⟨(R u109 Z2320 109),(R Z5564 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z6370,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z793 16),(R Z4534 u96 96),(R Z7387 u64 64),(R u16 Z793 16)⟩,⟨(R Z1759 u100 100),(R (R Z5234 u63 63) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2511 113),(R (R Z5704 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,(R Z6568 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,Z6952,(R u65 Z127 65)⟩,⟨(R u24 Z1156 24),Z4780,Z7612,(R u24 Z1156 24)⟩,⟨Z2041,(R Z5345 u84 84),Z2041,Z2041⟩,⟨Z2768,(R (R Z5852 u63 63) u127 127),Z2768,Z2768⟩⟩,⟨⟨(R Z351 u103 103),(R Z4158 u103 103),(R Z7106 u64 64),(R Z351 u103 103)⟩,⟨Z1353,(R (R (R Z4882 u63 63) u103 103) u127 127),(R Z7747 u64 64),Z1353⟩,⟨Z2217,(R Z5467 u100 100),Z2217,Z2217⟩,⟨(R u60 Z2947 60),(R Z6166 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z554,Z4343,Z7262,Z554⟩,⟨(R u93 Z1498 93),(R Z5157 u103 103),(R Z7816 u64 64),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5593,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z6416,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z906,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7514,Z906⟩,⟨(R Z1817 u103 103),(R Z5259 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z5726 u96 96) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z6604,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z6640,(R u1 Z18 1)⟩,⟨(R Z983 u84 84),Z4656,Z7537,(R Z983 u84 84)⟩,⟨Z1924,(R Z5286 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R Z5754 u100 100),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,Z3875,Z6997,Z268⟩,⟨(R u24 Z1210 24),Z4808,Z7694,(R u24 Z1210 24)⟩,⟨Z2083,(R (R Z5377 u84 84) u100 100),Z2083,Z2083⟩,⟨Z2803,Z6064,Z2803,Z2803⟩⟩,⟨⟨(R u1 Z420 1),(R Z4210 u96 96),Z7145,(R u1 Z420 1)⟩,⟨Z1395,(R Z5073 u84 84),(R Z7768 u64 64),Z1395⟩,⟨(R u60 Z2250 60),(R (R Z5508 u63 63) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3009 60),Z6242,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4414,Z7317,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5194 u84 84),(R Z7841 u64 64),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),(R (R Z5637 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3378,Z6504,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z6681,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R (R Z4708 u63 63) u127 127),Z7553,(R u93 Z1070 93)⟩,⟨Z1962,(R (R Z5309 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u60 Z2645 60),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z292,(R Z4006 u96 96),Z7017,Z292⟩,⟨(R u24 Z1227 24),Z4834,Z7712,(R u24 Z1227 24)⟩,⟨Z2158,(R Z5408 u84 84),Z2158,Z2158⟩,⟨(R u24 Z2850 24),Z6096,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z492,Z4246,(R Z7172 u64 64),Z492⟩,⟨(R u60 Z1420 60),Z5097,Z7784,(R u60 Z1420 60)⟩,⟨(R u45 Z2303 45),(R Z5542 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3067 60),Z6278,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4510 u63 63) u127 127),Z7362,(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5216,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2486 u80 80),(R Z5666 u100 100),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3463,Z6544,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,Z6892,(R u1 Z99 1)⟩,⟨Z1140,(R (R Z4767 u63 63) u127 127),Z7590,Z1140⟩,⟨Z1999,(R (R Z5329 u84 84) u96 96),Z1999,Z1999⟩,⟨Z2731,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2731,Z2731⟩⟩,⟨⟨Z325,(R (R Z4047 u63 63) u127 127),Z7082,Z325⟩,⟨Z1329,(R (R (R Z4858 u63 63) u96 96) u127 127),Z7735,Z1329⟩,⟨Z2188,(R Z5443 u96 96),Z2188,Z2188⟩,⟨(R Z2889 u88 88),Z6140,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4310 u63 63) u84 84) u127 127),Z7242,(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),(R Z5139 u96 96),(R Z7802 u64 64),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5568,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3182 u64 64),Z6382,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R Z4546 u96 96),(R Z7396 u64 64),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1763,(R Z5239 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R (R Z5710 u96 96) u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3510,Z6576,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3816,Z6961,(R u76 (R u68 Z172 68) 76)⟩,⟨Z1187,(R Z4785 u84 84),(R Z7617 u64 64),Z1187⟩,⟨Z2045,(R (R Z5355 u84 84) u103 103),Z2045,Z2045⟩,⟨Z2772,(R (R Z5862 u63 63) u127 127),Z2772,Z2772⟩⟩,⟨⟨(R u24 Z356 24),Z4170,Z7125,(R u24 Z356 24)⟩,⟨Z1357,(R (R Z4893 u63 63) u127 127),Z7751,Z1357⟩,⟨Z2224,Z5474,Z2224,Z2224⟩,⟨Z2965,Z6180,Z2965,Z2965⟩⟩,⟨⟨Z564,Z4354,Z7270,Z564⟩,⟨(R u29 Z1503 29),(R Z5167 u103 103),Z7820,(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R (R Z5600 u96 96) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,Z6424,Z3317,Z3317⟩⟩,⟨⟨(R Z930 u84 84),Z4595,Z7518,(R Z930 u84 84)⟩,⟨Z1823,(R Z5263 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2550 113),(R (R (R (R Z5731 u63 63) u96 96) u103 103) u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,Z6612,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z6654,(R u65 Z22 65)⟩,⟨(R u24 Z990 24),(R (R Z4670 u63 63) u127 127),Z7541,(R u24 Z990 24)⟩,⟨Z1937,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2602 113),(R (R Z5763 u100 100) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3879,Z7002,Z276⟩,⟨(R u24 Z1214 24),(R Z4815 u96 96),Z7698,(R u24 Z1214 24)⟩,⟨(R u109 Z2116 109),(R Z5383 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6072,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4220,Z7152,(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5078 u84 84) u100 100),Z7772,Z1406⟩,⟨(R u60 Z2259 60),(R Z5524 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6254,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4427 u96 96),Z7326,(R u16 Z685 16)⟩,⟨(R u93 Z1590 93),(R (R Z5198 u84 84) u100 100),Z7846,(R u93 Z1590 93)⟩,⟨(R u16 Z2453 16),(R (R Z5646 u63 63) u127 127),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3386,Z6514,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z6688 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),(R (R Z4732 u63 63) u127 127),Z7558,(R u93 Z1088 93)⟩,⟨Z1969,(R Z5315 u84 84),Z1969,Z1969⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z296,Z4015,Z7025,Z296⟩,⟨(R u93 Z1286 93),(R Z4839 u100 100),Z7718,(R u93 Z1286 93)⟩,⟨Z2162,(R (R (R Z5417 u63 63) u84 84) u127 127),Z2162,Z2162⟩,⟨(R u24 Z2859 24),Z6108,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4252 u63 63) u127 127),Z7206,(R u76 Z498 76)⟩,⟨(R u60 Z1428 60),(R Z5104 u96 96),Z7789,(R u60 Z1428 60)⟩,⟨(R u45 Z2312 45),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6292 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4519 u96 96),Z7370,(R u16 Z779 16)⟩,⟨Z1723,Z5223,Z1723,Z1723⟩,⟨(R u49 Z2494 49),Z5673,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3472,Z6552,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z6896,(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z4772,Z7595,(R Z1145 u88 88)⟩,⟨Z2032,(R Z5333 u84 84),Z2032,Z2032⟩,⟨Z2748,Z5839,Z2748,Z2748⟩⟩,⟨⟨Z332,(R Z4126 u84 84),Z7087,Z332⟩,⟨Z1342,(R Z4862 u100 100),Z7739,Z1342⟩,⟨Z2199,(R Z5457 u96 96),Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z6148,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z543 76),Z4319,Z7250,(R u76 Z543 76)⟩,⟨(R u93 Z1490 93),(R Z5143 u96 96),Z7806,(R u93 Z1490 93)⟩,⟨Z2329,Z5575,Z2329,Z2329⟩,⟨Z3198,Z6392,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4551 u63 63) u96 96) u127 127),Z7493,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1787,(R (R Z5246 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u113 Z2519 113),(R (R (R (R Z5716 u63 63) u96 96) u100 100) u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3550,Z6584,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3825,(R Z6970 u64 64),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R Z4789 u84 84) u100 100),(R Z7622 u64 64),(R Z1197 u88 88)⟩,⟨Z2052,(R (R (R Z5363 u84 84) u96 96) u100 100),Z2052,Z2052⟩,⟨Z2776,(R (R Z5871 u63 63) u127 127),Z2776,Z2776⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4186 u63 63) u127 127),Z7130,(R u24 Z363 24)⟩,⟨Z1368,(R (R Z4903 u63 63) u127 127),Z7755,Z1368⟩,⟨Z2236,(R (R Z5480 u63 63) u127 127),Z2236,Z2236⟩,⟨Z2989,Z6194,Z2989,Z2989⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4367 u63 63) u127 127),Z7281,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u29 Z1507 29),Z5174,Z7825,(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R Z5604 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3321,Z6432,Z3321,Z3321⟩⟩,⟨⟨Z934,Z4615,Z7523,Z934⟩,⟨Z1830,(R (R Z5269 u100 100) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z5736 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,Z6618,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,Z6662,(R u65 Z26 65)⟩,⟨(R u24 Z996 24),(R (R Z4690 u63 63) u127 127),(R Z7545 u64 64),(R u24 Z996 24)⟩,⟨Z1946,(R (R Z5297 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2612 113),(R Z5769 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z3978,Z7007,Z284⟩,⟨(R u24 Z1218 24),Z4822,Z7703,(R u24 Z1218 24)⟩,⟨Z2133,(R (R (R Z5389 u63 63) u84 84) u127 127),Z2133,Z2133⟩,⟨(R (R Z2838 u103 103) u127 127),Z6080,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z469,Z4226,Z7158,Z469⟩,⟨Z1410,(R Z5083 u84 84),Z7776,Z1410⟩,⟨(R u76 Z2275 76),(R (R Z5532 u96 96) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3051 u127 127),Z6262,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4444,Z7347,(R Z719 u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5202 u84 84),(R Z7852 u64 64),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2469,(R Z5654 u96 96),Z2469,Z2469⟩,⟨Z3422,Z6528,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3724,(R Z6700 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1107 24),Z4755,Z7579,(R u24 Z1107 24)⟩,⟨Z1974,(R (R Z5319 u84 84) u103 103),Z1974,Z1974⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z5807,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z300,Z4023,(R Z7030 u64 64),Z300⟩,⟨(R u93 Z1299 93),(R (R Z4849 u96 96) u100 100),(R Z7722 u64 64),(R u93 Z1299 93)⟩,⟨Z2177,Z5426,Z2177,Z2177⟩,⟨Z2871,Z6126,Z2871,Z2871⟩⟩,⟨⟨Z502,(R Z4260 u84 84),Z7217,Z502⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5116 u96 96),Z7794,(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2316 109),(R Z5559 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6362,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4526 u96 96),Z7381,(R u16 Z786 16)⟩,⟨Z1736,(R Z5227 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z5692 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z6561,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3767,Z6948,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1149 24),(R Z4776 u103 103),Z7603,(R u24 Z1149 24)⟩,⟨Z2036,(R (R (R Z5339 u63 63) u84 84) u127 127),Z2036,Z2036⟩,⟨Z2754,Z5845,Z2754,Z2754⟩⟩,⟨⟨Z347,(R Z4146 u96 96),Z7092,Z347⟩,⟨Z1348,(R (R (R Z4867 u63 63) u100 100) u127 127),Z7743,Z1348⟩,⟨Z2210,(R Z5462 u96 96),Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z6156,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4334,Z7257,(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),(R Z5151 u100 100),Z7810,(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z5583 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z6408,Z3209,Z3209⟩⟩,⟨⟨Z883,(R (R Z4558 u100 100) u103 103),Z7498,Z883⟩,⟨(R (R Z1812 u100 100) u103 103),Z5252,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2524 49),(R Z5720 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3569,Z6594,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3859,Z6987,(R u65 Z233 65)⟩,⟨(R u24 Z1202 24),(R (R (R Z4798 u63 63) u84 84) u127 127),(R Z7631 u64 64),(R u24 Z1202 24)⟩,⟨Z2070,(R (R Z5367 u84 84) u96 96),Z2070,Z2070⟩,⟨Z2781,Z6038,Z2781,Z2781⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R Z4192 u84 84),Z7134,(R u24 (R u16 Z373 16) 24)⟩,⟨Z1382,(R Z5062 u96 96),Z7759,Z1382⟩,⟨Z2240,Z5490,Z2240,Z2240⟩,⟨(R Z2993 u124 124),Z6202,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4382 u100 100),(R Z7291 u64 64),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u93 Z1531 93),(R (R Z5182 u63 63) u127 127),(R Z7831 u64 64),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R (R Z5609 u100 100) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z6442,Z3333,Z3333⟩⟩,⟨⟨Z957,(R Z4631 u103 103),Z7528,Z957⟩,⟨Z1871,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R (R (R Z5742 u63 63) u96 96) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3637,Z6623,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z6632,(R u1 Z8 1)⟩,⟨Z979,(R (R (R Z4648 u63 63) u103 103) u127 127),Z7534,Z979⟩,⟨(R u109 Z1906 109),Z5283,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),(R (R (R Z5749 u63 63) u96 96) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z262,Z3868,Z6994,Z262⟩,⟨(R u24 Z1207 24),(R Z4803 u100 100),Z7691,(R u24 Z1207 24)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5373 u84 84) u100 100),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2786,Z6058,Z2786,Z2786⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4202,Z7142,(R (R Z403 u80 80) u88 88)⟩,⟨Z1391,Z5068,(R Z7765 u64 64),Z1391⟩,⟨(R u60 Z2245 60),Z5499,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2999,Z6214,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4402,Z7312,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5189 u63 63) u127 127),Z7838,(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),(R Z5627 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,Z6498,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z6676,(R u65 Z34 65)⟩,⟨(R u24 Z1007 24),Z4703,Z7550,(R u24 Z1007 24)⟩,⟨Z1954,Z5305,Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R Z5779 u100 100),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z289,Z3992,Z7013,Z289⟩,⟨(R u24 Z1224 24),(R Z4830 u103 103),Z7709,(R u24 Z1224 24)⟩,⟨Z2152,(R Z5401 u84 84),Z2152,Z2152⟩,⟨(R u24 Z2844 24),Z6090,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u76 Z488 76),Z4235,Z7165,(R u76 Z488 76)⟩,⟨Z1415,(R Z5091 u96 96),(R Z7781 u64 64),Z1415⟩,⟨(R u45 Z2299 45),(R Z5538 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3061 60),Z6272,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4468 u63 63) u127 127),Z7356,(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5208,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2483 u80 80),(R Z5661 u96 96),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3455,Z6538,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z6712 u64 64),(R u65 Z70 65)⟩,⟨Z1128,Z4761,Z7586,Z1128⟩,⟨Z1987,(R Z5325 u84 84),Z1987,Z1987⟩,⟨(R u113 Z2714 113),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,Z4042,Z7059,Z321⟩,⟨Z1322,(R Z4854 u96 96),(R Z7732 u64 64),Z1322⟩,⟨Z2185,Z5436,Z2185,Z2185⟩,⟨Z2880,Z6134,Z2880,Z2880⟩⟩,⟨⟨Z531,(R Z4280 u84 84),Z7239,Z531⟩,⟨(R u29 Z1483 29),Z5131,Z7799,(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3179 u64 64),Z6376,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4535 u96 96),Z7390,(R u16 Z797 16)⟩,⟨(R Z1760 u100 100),(R Z5236 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2512 113),(R (R Z5707 u63 63) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z6570,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,Z6953,(R u65 Z128 65)⟩,⟨(R u24 Z1158 24),Z4782,Z7614,(R u24 Z1158 24)⟩,⟨Z2042,(R Z5347 u84 84),Z2042,Z2042⟩,⟨Z2769,Z5855,Z2769,Z2769⟩⟩,⟨⟨(R Z352 u103 103),(R Z4160 u103 103),Z7119,(R Z352 u103 103)⟩,⟨Z1354,Z4884,Z7748,Z1354⟩,⟨Z2219,(R Z5469 u100 100),Z2219,Z2219⟩,⟨(R u60 Z2958 60),(R Z6167 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z555,Z4346,Z7263,Z555⟩,⟨(R u93 Z1499 93),Z5158,(R Z7817 u64 64),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z5597 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3314 u96 96) u127 127),Z6418,(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨Z907,(R Z4590 u103 103),Z7515,Z907⟩,⟨Z1819,(R (R Z5260 u96 96) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2530 49),(R (R Z5727 u96 96) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3578,Z6606,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,Z6644,(R u65 Z19 65)⟩,⟨(R Z985 u84 84),Z4666,(R Z7538 u64 64),(R Z985 u84 84)⟩,⟨Z1925,(R Z5287 u103 103),Z1925,Z1925⟩,⟨(R u49 Z2589 49),(R Z5757 u100 100),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z269,Z3876,Z6999,Z269⟩,⟨(R u24 Z1211 24),Z4809,Z7695,(R u24 Z1211 24)⟩,⟨(R u45 Z2084 45),(R (R Z5378 u84 84) u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2810,Z6066,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z421 1),(R Z4212 u96 96),Z7146,(R u1 Z421 1)⟩,⟨Z1396,(R Z5074 u84 84),Z7769,Z1396⟩,⟨Z2253,Z5516,Z2253,Z2253⟩,⟨Z3041,Z6244,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4416,Z7318,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5195 u84 84),(R Z7842 u64 64),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z5638,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3382,Z6508,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z6682,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R Z4719 u63 63) u127 127),Z7554,(R u93 Z1076 93)⟩,⟨Z1963,(R (R Z5312 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u60 Z2646 60),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z293,(R Z4008 u96 96),Z7020,Z293⟩,⟨Z1254,Z4836,Z7713,Z1254⟩,⟨Z2159,(R (R (R Z5411 u63 63) u84 84) u127 127),Z2159,Z2159⟩,⟨Z2852,(R Z6098 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z495,Z4247,Z7174,Z495⟩,⟨(R u60 Z1422 60),Z5098,Z7785,(R u60 Z1422 60)⟩,⟨(R u45 Z2306 45),(R (R Z5543 u100 100) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3068 60),Z6280,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4512 u63 63) u127 127),Z7363,(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5217,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2487 u80 80),(R Z5667 u100 100),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3464,Z6546,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z6893,(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R Z4768 u84 84),Z7591,(R Z1142 u88 88)⟩,⟨Z2001,(R (R Z5330 u84 84) u100 100),Z2001,Z2001⟩,⟨Z2734,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2734,Z2734⟩⟩,⟨⟨Z328,(R (R Z4048 u63 63) u127 127),Z7084,Z328⟩,⟨Z1330,(R Z4859 u100 100),Z7736,Z1330⟩,⟨Z2189,(R (R Z5453 u63 63) u127 127),Z2189,Z2189⟩,⟨(R Z2891 u88 88),Z6142,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u76 Z539 76),Z4314,(R Z7247 u64 64),(R u76 Z539 76)⟩,⟨(R u93 Z1487 93),(R (R Z5140 u96 96) u103 103),Z7803,(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R Z5571 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z6384,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),(R Z4547 u96 96),Z7490,(R u16 (R Z803 u12 12) 16)⟩,⟨Z1765,Z5240,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z5711 u96 96) u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,Z6578,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3821,Z6962,(R u76 (R u68 Z178 68) 76)⟩,⟨Z1193,(R Z4786 u84 84),Z7618,Z1193⟩,⟨Z2047,(R Z5357 u84 84),Z2047,Z2047⟩,⟨Z2773,Z5864,Z2773,Z2773⟩⟩,⟨⟨Z357,Z4172,(R Z7127 u64 64),Z357⟩,⟨Z1358,Z4896,Z7752,Z1358⟩,⟨Z2225,Z5476,Z2225,Z2225⟩,⟨Z2978,Z6182,Z2978,Z2978⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4356,Z7272,(R u76 (R u68 Z593 68) 76)⟩,⟨(R u29 Z1504 29),(R Z5168 u103 103),Z7821,(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z5601 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,Z6426,Z3318,Z3318⟩⟩,⟨⟨(R Z931 u84 84),Z4596,Z7519,(R Z931 u84 84)⟩,⟨Z1824,(R Z5264 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2551 113),(R Z5732 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,Z6614,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,Z6656,(R u65 Z23 65)⟩,⟨Z991,(R (R Z4671 u63 63) u127 127),Z7542,Z991⟩,⟨Z1940,Z5292,Z1940,Z1940⟩,⟨(R u113 Z2603 113),(R (R Z5764 u100 100) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z3881,Z7003,Z277⟩,⟨(R u24 Z1215 24),(R Z4816 u100 100),Z7699,(R u24 Z1215 24)⟩,⟨(R u109 Z2121 109),(R Z5385 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),Z6074,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4222 u103 103),Z7154,(R u65 Z447 65)⟩,⟨Z1407,(R Z5079 u84 84),Z7773,Z1407⟩,⟨(R Z2264 u12 12),Z5526,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6256,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z686 16),Z4435,Z7343,(R u16 Z686 16)⟩,⟨(R u93 Z1591 93),(R Z5199 u84 84),(R Z7847 u64 64),(R u93 Z1591 93)⟩,⟨(R Z2456 u64 64),(R (R Z5649 u63 63) u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3412,Z6516,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,Z6692,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1091,Z4751,Z7559,Z1091⟩,⟨Z1971,(R (R Z5316 u84 84) u96 96),Z1971,Z1971⟩,⟨(R (R Z2676 u84 84) u124 124),Z5798,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z297,Z4016,(R Z7026 u64 64),Z297⟩,⟨(R u93 Z1287 93),(R Z4841 u103 103),Z7719,(R u93 Z1287 93)⟩,⟨Z2164,(R Z5420 u96 96),Z2164,Z2164⟩,⟨Z2867,Z6114,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z499 76),(R Z4254 u84 84),Z7207,(R u76 Z499 76)⟩,⟨(R u60 Z1431 60),Z5110,(R Z7790 u64 64),(R u60 Z1431 60)⟩,⟨(R u109 Z2313 109),Z5553,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6350,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4520 u96 96),Z7371,(R u16 Z780 16)⟩,⟨Z1729,(R Z5224 u96 96),Z1729,Z1729⟩,⟨(R u49 Z2495 49),(R (R Z5679 u63 63) u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3488,Z6554,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z6898,(R u1 Z104 1)⟩,⟨Z1146,(R Z4773 u96 96),Z7598,Z1146⟩,⟨Z2033,(R Z5334 u84 84),Z2033,Z2033⟩,⟨Z2749,Z5841,Z2749,Z2749⟩⟩,⟨⟨Z334,(R Z4128 u84 84),Z7088,Z334⟩,⟨Z1343,(R Z4863 u100 100),(R Z7740 u64 64),Z1343⟩,⟨Z2204,(R Z5458 u96 96),Z2204,Z2204⟩,⟨(R u113 Z2927 113),Z6150,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4326 u96 96),Z7251,(R u76 Z544 76)⟩,⟨(R u93 Z1491 93),(R Z5144 u96 96),(R Z7807 u64 64),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z5576 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,Z6396,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4552 u63 63) u96 96) u127 127),Z7494,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1788,(R Z5247 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R (R Z5717 u96 96) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,Z6586,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,Z6983,(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R (R Z4791 u84 84) u103 103),Z7625,(R Z1198 u88 88)⟩,⟨Z2053,(R (R Z5364 u84 84) u96 96),Z2053,Z2053⟩,⟨Z2777,Z6030,Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z4187 u63 63) u127 127),Z7131,(R u24 (R u16 Z367 16) 24)⟩,⟨Z1369,(R Z5057 u84 84),Z7756,Z1369⟩,⟨Z2237,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2237,Z2237⟩,⟨Z2990,Z6196,Z2990,Z2990⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4370,(R Z7282 u64 64),(R u76 (R u68 Z600 68) 76)⟩,⟨(R u29 Z1508 29),(R (R Z5177 u63 63) u127 127),(R Z7826 u64 64),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z5606 u96 96),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3323,Z6434,Z3323,Z3323⟩⟩,⟨⟨Z936,(R (R Z4619 u63 63) u127 127),Z7524,Z936⟩,⟨Z1832,(R Z5270 u100 100),Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R (R Z5737 u63 63) u96 96) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z6619,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z6664,(R u65 Z27 65)⟩,⟨Z998,(R (R Z4691 u63 63) u127 127),Z7546,Z998⟩,⟨Z1947,Z5298,Z1947,Z1947⟩,⟨(R u113 Z2613 113),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3980,(R Z7008 u64 64),Z285⟩,⟨(R u24 Z1219 24),Z4824,(R Z7704 u64 64),(R u24 Z1219 24)⟩,⟨Z2136,(R (R Z5392 u84 84) u103 103),Z2136,Z2136⟩,⟨(R (R Z2839 u103 103) u127 127),Z6082,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,Z4227,Z7159,Z478⟩,⟨Z1411,(R Z5084 u84 84),Z7777,Z1411⟩,⟨(R u76 Z2281 76),(R Z5533 u96 96),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u60 Z3054 60),Z6264,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4451,Z7350,(R Z720 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5203 u84 84),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2472,(R (R Z5655 u96 96) u103 103),Z2472,Z2472⟩,⟨Z3424,(R Z6532 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,Z6701,(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),(R Z4757 u96 96),Z7581,(R u24 Z1108 24)⟩,⟨Z1975,(R Z5320 u84 84),Z1975,Z1975⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z5809,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z308,Z4025,(R Z7035 u64 64),Z308⟩,⟨Z1304,(R Z4850 u96 96),Z7725,Z1304⟩,⟨Z2178,Z5427,Z2178,Z2178⟩,⟨Z2872,Z6128,Z2872,Z2872⟩⟩,⟨⟨Z503,(R (R Z4270 u84 84) u96 96),Z7218,Z503⟩,⟨(R u29 Z1471 29),(R Z5117 u100 100),(R Z7795 u64 64),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R Z5560 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6364,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4527 u96 96),Z7383,(R u16 Z787 16)⟩,⟨Z1737,Z5228,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z5693,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z6563,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3773,Z6949,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1151 24),Z4777,Z7605,(R u24 Z1151 24)⟩,⟨Z2037,(R Z5340 u84 84),Z2037,Z2037⟩,⟨Z2757,(R (R Z5846 u63 63) u127 127),Z2757,Z2757⟩⟩,⟨⟨(R Z348 u103 103),(R Z4147 u96 96),Z7093,(R Z348 u103 103)⟩,⟨Z1349,(R (R Z4875 u63 63) u127 127),Z7744,Z1349⟩,⟨Z2211,(R (R (R Z5463 u63 63) u96 96) u127 127),Z2211,Z2211⟩,⟨(R u113 Z2939 113),Z6160,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4336,Z7258,(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),(R Z5152 u100 100),(R Z7811 u64 64),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z5586 u63 63) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3304,Z6410,Z3304,Z3304⟩⟩,⟨⟨Z894,(R (R Z4559 u100 100) u103 103),(R Z7500 u64 64),Z894⟩,⟨(R (R Z1813 u100 100) u103 103),Z5253,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),(R Z5723 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3570,Z6596,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3860,Z6990,(R u65 Z239 65)⟩,⟨(R u24 Z1203 24),Z4799,(R Z7632 u64 64),(R u24 Z1203 24)⟩,⟨Z2071,(R (R Z5368 u84 84) u96 96),Z2071,Z2071⟩,⟨Z2782,Z6046,Z2782,Z2782⟩⟩,⟨⟨(R u68 Z380 68),Z4194,Z7137,(R u68 Z380 68)⟩,⟨Z1383,(R Z5063 u100 100),Z7760,Z1383⟩,⟨Z2241,Z5492,Z2241,Z2241⟩,⟨(R Z2994 u124 124),Z6204,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4388,Z7307,(R u76 Z607 76)⟩,⟨(R u93 Z1532 93),Z5183,(R Z7832 u64 64),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R Z5612 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3335,Z6444,Z3335,Z3335⟩⟩,⟨⟨Z958,(R Z4636 u103 103),Z7529,Z958⟩,⟨(R u45 Z1873 45),(R Z5277 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,(R Z5743 u96 96),Z2575,Z2575⟩,⟨Z3639,Z6624,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z6634,(R u1 Z12 1)⟩,⟨Z980,Z4652,Z7535,Z980⟩,⟨(R u109 Z1917 109),(R (R Z5284 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2586 49),(R (R (R Z5752 u63 63) u96 96) u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z263,Z3873,Z6995,Z263⟩,⟨(R u24 Z1208 24),(R Z4805 u103 103),Z7692,(R u24 Z1208 24)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R (R Z5374 u84 84) u100 100) u103 103),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z2787,Z6060,Z2787,Z2787⟩⟩,⟨⟨Z406,Z4203,Z7143,Z406⟩,⟨Z1393,Z5069,Z7766,Z1393⟩,⟨Z2247,Z5501,Z2247,Z2247⟩,⟨(R u60 Z3002 60),Z6224,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4403,Z7313,(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u96 96),(R (R Z5192 u63 63) u127 127),(R Z7839 u64 64),(R Z1552 u96 96)⟩,⟨(R u45 Z2397 45),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3375,Z6500,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z6678,Z35⟩,⟨(R Z1013 u4 4),(R (R Z4706 u63 63) u127 127),(R Z7551 u64 64),(R Z1013 u4 4)⟩,⟨Z1956,(R (R Z5306 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2626,(R Z5781 u100 100),Z2626,Z2626⟩⟩,⟨⟨Z290,Z3994,Z7014,Z290⟩,⟨(R u24 Z1225 24),Z4831,Z7710,(R u24 Z1225 24)⟩,⟨Z2156,(R Z5404 u84 84),Z2156,Z2156⟩,⟨Z2846,Z6092,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z489 76),Z4236,(R Z7166 u64 64),(R u76 Z489 76)⟩,⟨(R u60 Z1417 60),(R Z5092 u100 100),Z7782,(R u60 Z1417 60)⟩,⟨(R u45 Z2301 45),(R Z5540 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3062 60),Z6274,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z750,(R Z4470 u96 96),Z7357,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5209,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),(R (R (R Z5662 u63 63) u96 96) u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3456,Z6540,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,Z6887,(R u65 Z71 65)⟩,⟨Z1138,Z4763,(R Z7587 u64 64),Z1138⟩,⟨Z1996,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z322,Z4043,Z7060,Z322⟩,⟨Z1323,(R Z4855 u96 96),Z7733,Z1323⟩,⟨Z2186,Z5441,Z2186,Z2186⟩,⟨Z2883,Z6136,Z2883,Z2883⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4284 u84 84) u103 103),Z7240,(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5137 u63 63) u127 127),Z7800,(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5566,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),Z6378,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R Z4536 u96 96),(R Z7391 u64 64),(R u16 (R Z798 u12 12) 16)⟩,⟨(R Z1761 u100 100),(R Z5237 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2513 113),(R (R Z5708 u96 96) u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z6572,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,Z6954,(R u65 Z129 65)⟩,⟨Z1167,(R (R Z4783 u63 63) u127 127),Z7615,Z1167⟩,⟨Z2043,(R Z5350 u84 84),Z2043,Z2043⟩,⟨Z2770,(R (R Z5856 u63 63) u127 127),Z2770,Z2770⟩⟩,⟨⟨Z353,Z4164,Z7121,Z353⟩,⟨Z1355,Z4887,Z7749,Z1355⟩,⟨Z2220,(R (R (R Z5472 u63 63) u100 100) u127 127),Z2220,Z2220⟩,⟨(R u60 Z2959 60),(R Z6168 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z556,Z4351,Z7266,Z556⟩,⟨(R u29 Z1501 29),Z5160,Z7818,(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R (R Z5598 u96 96) u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),Z6420,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z926,(R Z4591 u103 103),Z7516,Z926⟩,⟨Z1820,(R Z5261 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2532 49),(R (R Z5728 u96 96) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3579,Z6608,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,Z6648,(R u65 Z20 65)⟩,⟨(R Z986 u84 84),Z4667,Z7539,(R Z986 u84 84)⟩,⟨Z1930,(R Z5288 u103 103),Z1930,Z1930⟩,⟨(R u49 Z2590 49),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z3877,(R Z7000 u64 64),Z270⟩,⟨(R u24 Z1212 24),(R (R Z4812 u63 63) u127 127),(R Z7696 u64 64),(R u24 Z1212 24)⟩,⟨(R u109 Z2110 109),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z6068,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4218,Z7149,(R u65 Z434 65)⟩,⟨Z1401,(R Z5076 u84 84),Z7770,Z1401⟩,⟨(R u60 Z2254 60),(R (R Z5520 u63 63) u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3045,Z6250,Z3045,Z3045⟩⟩,⟨⟨Z671,(R (R Z4419 u63 63) u127 127),Z7321,Z671⟩,⟨(R u29 Z1564 29),(R Z5196 u84 84),Z7844,(R u29 Z1564 29)⟩,⟨Z2435,(R (R Z5642 u63 63) u127 127),Z2435,Z2435⟩,⟨Z3384,Z6510,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z6683,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R Z4730 u63 63) u127 127),Z7555,(R u93 Z1077 93)⟩,⟨Z1966,(R Z5313 u84 84),Z1966,Z1966⟩,⟨(R u60 Z2648 60),(R Z5791 u103 103),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z294,(R Z4010 u100 100),(R Z7021 u64 64),Z294⟩,⟨(R u29 Z1255 29),(R (R Z4837 u63 63) u127 127),Z7715,(R u29 Z1255 29)⟩,⟨Z2160,(R Z5413 u84 84),Z2160,Z2160⟩,⟨(R u24 Z2853 24),(R Z6100 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4250 u63 63) u127 127),Z7204,(R u76 Z496 76)⟩,⟨Z1424,Z5100,(R Z7786 u64 64),Z1424⟩,⟨(R u45 Z2307 45),(R Z5545 u100 100),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3072 60),Z6284,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4514 u96 96) u100 100),Z7364,(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5218,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5668 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3469,Z6548,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,Z6894,(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z4769,Z7592,(R Z1143 u88 88)⟩,⟨Z2030,(R Z5331 u84 84),Z2030,Z2030⟩,⟨Z2742,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2742,Z2742⟩⟩,⟨⟨Z329,Z4122,Z7085,Z329⟩,⟨Z1333,(R (R Z4860 u100 100) u103 103),Z7737,Z1333⟩,⟨Z2197,(R Z5455 u96 96),Z2197,Z2197⟩,⟨(R Z2892 u88 88),Z6144,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u76 Z541 76),Z4316,Z7248,(R u76 Z541 76)⟩,⟨(R u93 Z1488 93),(R Z5141 u96 96),Z7804,(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5572,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,Z6386,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4549 u63 63) u96 96) u127 127),Z7491,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5242,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z5712 u96 96) u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3545,Z6580,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),Z3823,Z6965,(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨(R Z1195 u88 88),(R Z4787 u84 84),Z7620,(R Z1195 u88 88)⟩,⟨Z2048,(R Z5358 u84 84),Z2048,Z2048⟩,⟨Z2774,(R (R Z5865 u63 63) u127 127),Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4174,Z7128,(R u24 (R u16 Z361 16) 24)⟩,⟨Z1359,(R (R Z4897 u63 63) u127 127),(R Z7753 u64 64),Z1359⟩,⟨Z2231,Z5477,Z2231,Z2231⟩,⟨Z2979,Z6184,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z594 76),Z4364,Z7276,(R u76 Z594 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z7822 u64 64),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R Z5602 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,Z6428,Z3319,Z3319⟩⟩,⟨⟨(R Z932 u84 84),Z4603,(R Z7521 u64 64),(R Z932 u84 84)⟩,⟨Z1826,(R Z5266 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R Z5733 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,Z6616,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z6658,(R u65 Z24 65)⟩,⟨Z993,(R (R Z4672 u63 63) u127 127),Z7543,Z993⟩,⟨Z1943,Z5293,Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3902,Z7004,Z281⟩,⟨(R u24 Z1216 24),(R Z4818 u103 103),Z7700,(R u24 Z1216 24)⟩,⟨(R u109 Z2122 109),(R Z5386 u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6076,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z455,(R Z4223 u103 103),Z7155,Z455⟩,⟨Z1408,(R Z5081 u84 84),Z7774,Z1408⟩,⟨Z2269,Z5527,Z2269,Z2269⟩,⟨(R Z3049 u124 124),Z6258,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z696,(R Z4438 u103 103),Z7344,Z696⟩,⟨(R u93 Z1593 93),(R (R Z5200 u84 84) u103 103),(R Z7848 u64 64),(R u93 Z1593 93)⟩,⟨Z2466,(R (R Z5652 u63 63) u127 127),Z2466,Z2466⟩,⟨Z3413,Z6520,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3721,Z6694,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,(R Z4752 u84 84),(R Z7565 u64 64),Z1095⟩,⟨Z1972,(R (R Z5317 u84 84) u100 100),Z1972,Z1972⟩,⟨(R (R Z2677 u84 84) u100 100),Z5800,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z298,(R Z4019 u103 103),Z7028,Z298⟩,⟨(R u93 Z1292 93),Z4844,Z7720,(R u93 Z1292 93)⟩,⟨Z2170,(R Z5423 u103 103),Z2170,Z2170⟩,⟨Z2868,Z6118,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z500 76),(R Z4256 u84 84),Z7208,(R u76 Z500 76)⟩,⟨(R Z1434 u12 12),Z5111,Z7792,(R Z1434 u12 12)⟩,⟨(R u109 Z2314 109),Z5554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6352,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4522 u96 96) u103 103),Z7375,(R u16 Z781 16)⟩,⟨Z1730,(R Z5225 u100 100),Z1730,Z1730⟩,⟨(R u49 Z2505 49),(R Z5682 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,Z6556,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R Z6900 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1147 u88 88),(R Z4774 u100 100),Z7599,(R Z1147 u88 88)⟩,⟨Z2034,(R Z5335 u84 84),Z2034,Z2034⟩,⟨Z2750,(R (R Z5842 u63 63) u127 127),Z2750,Z2750⟩⟩,⟨⟨Z340,Z4132,Z7089,Z340⟩,⟨Z1346,(R Z4864 u100 100),Z7741,Z1346⟩,⟨Z2207,(R Z5459 u96 96),Z2207,Z2207⟩,⟨(R u113 Z2928 113),Z6154,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4327 u96 96),Z7254,(R u76 Z545 76)⟩,⟨(R u93 Z1492 93),(R Z5146 u96 96),Z7808,(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5579,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,(R Z6400 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4556 u100 100),Z7495,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R Z5250 u103 103),Z1789,Z1789⟩,⟨Z2522,(R Z5718 u96 96),Z2522,Z2522⟩,⟨Z3564,Z6588,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,Z6985,(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R Z4792 u84 84),(R Z7629 u64 64),(R Z1199 u88 88)⟩,⟨Z2055,(R (R (R Z5365 u84 84) u96 96) u103 103),Z2055,Z2055⟩,⟨Z2778,Z6032,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4188 u63 63) u127 127),Z7132,(R u16 Z368 16)⟩,⟨Z1370,Z5058,Z7757,Z1370⟩,⟨Z2238,Z5488,Z2238,Z2238⟩,⟨Z2991,Z6198,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z601 76),Z4374,Z7285,(R u76 Z601 76)⟩,⟨(R u29 Z1509 29),Z5178,Z7828,(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z6436,Z3325,Z3325⟩⟩,⟨⟨Z941,(R (R Z4620 u63 63) u127 127),Z7525,Z941⟩,⟨Z1835,(R Z5271 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2556 113),(R Z5738 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,Z6620,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z6668,(R u65 Z28 65)⟩,⟨(R u24 Z1000 24),(R (R Z4692 u63 63) u127 127),Z7547,(R u24 Z1000 24)⟩,⟨Z1948,Z5299,Z1948,Z1948⟩,⟨(R u113 Z2614 113),(R Z5774 u100 100),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z3982,Z7009,Z286⟩,⟨(R u24 Z1220 24),(R (R Z4825 u63 63) u127 127),Z7705,(R u24 Z1220 24)⟩,⟨Z2146,(R (R Z5393 u84 84) u103 103),Z2146,Z2146⟩,⟨Z2840,Z6084,Z2840,Z2840⟩⟩,⟨⟨(R Z481 u12 12),Z4231,Z7160,(R Z481 u12 12)⟩,⟨Z1412,(R Z5086 u84 84),Z7778,Z1412⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5534 u96 96) u103 103),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u60 Z3055 60),Z6266,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4462,Z7353,(R Z721 u80 80)⟩,⟨Z1659,(R Z5204 u84 84),Z1659,Z1659⟩,⟨Z2473,(R Z5656 u96 96),Z2473,Z2473⟩,⟨Z3427,Z6534,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,Z6704,(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R Z4758 u100 100),Z7582,(R u24 Z1111 24)⟩,⟨Z1976,(R Z5321 u84 84),Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R (R Z5810 u63 63) u127 127),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z309,Z4027,(R Z7036 u64 64),Z309⟩,⟨Z1307,(R (R Z4851 u96 96) u103 103),(R Z7726 u64 64),Z1307⟩,⟨Z2182,(R (R Z5430 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2874,Z6130,Z2874,Z2874⟩⟩,⟨⟨Z510,(R (R Z4272 u84 84) u96 96),Z7220,Z510⟩,⟨(R u29 Z1473 29),Z5122,(R Z7796 u64 64),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z5561 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6366,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z791 16),(R Z4528 u96 96),Z7384,(R u16 Z791 16)⟩,⟨Z1755,Z5230,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R Z5697 u63 63) u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,Z6564,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,Z6950,(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),Z4778,Z7606,(R u24 Z1154 24)⟩,⟨Z2038,(R (R Z5341 u84 84) u96 96),Z2038,Z2038⟩,⟨Z2762,Z5848,Z2762,Z2762⟩⟩,⟨⟨(R Z349 u103 103),(R Z4148 u96 96),Z7098,(R Z349 u103 103)⟩,⟨Z1351,(R Z4878 u103 103),Z7745,Z1351⟩,⟨Z2212,(R Z5464 u100 100),Z2212,Z2212⟩,⟨Z2942,Z6162,Z2942,Z2942⟩⟩,⟨⟨Z550,(R Z4338 u103 103),Z7259,Z550⟩,⟨(R u93 Z1496 93),(R Z5153 u100 100),(R Z7814 u64 64),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z5589,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6412,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z904,(R (R Z4560 u100 100) u103 103),Z7512,Z904⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5257 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,(R Z6600 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z244,Z3861,(R Z6991 u64 64),Z244⟩,⟨(R u24 Z1204 24),Z4800,Z7688,(R u24 Z1204 24)⟩,⟨Z2072,(R (R Z5369 u84 84) u96 96),Z2072,Z2072⟩,⟨Z2783,Z6048,Z2783,Z2783⟩⟩,⟨⟨Z383,Z4195,Z7138,Z383⟩,⟨Z1384,Z5064,Z7761,Z1384⟩,⟨Z2242,(R (R Z5493 u63 63) u127 127),Z2242,Z2242⟩,⟨(R Z2995 u124 124),Z6208,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z4390 u103 103),Z7309,(R u76 (R u68 Z611 68) 76)⟩,⟨(R u93 Z1533 93),Z5185,Z7833,(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3337,(R Z6448 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z959,(R Z4643 u103 103),Z7531,Z959⟩,⟨(R u45 Z1879 45),Z5278,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2576 49),(R Z5745 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3641,(R Z6626 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36991 ok36991)
