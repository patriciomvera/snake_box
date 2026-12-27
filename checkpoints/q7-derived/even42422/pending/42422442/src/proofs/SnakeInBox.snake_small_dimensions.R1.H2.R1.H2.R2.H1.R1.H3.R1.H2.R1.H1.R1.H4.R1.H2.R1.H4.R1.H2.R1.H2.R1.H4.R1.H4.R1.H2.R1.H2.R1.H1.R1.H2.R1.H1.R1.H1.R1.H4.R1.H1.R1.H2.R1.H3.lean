import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 1130504670935449612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547813) (lf 9076626823570268815372) (lf 16443547813) (lf 16443547813))) (node (node (lf 11342520455) (lf 783718705078321192) (lf 11342520455) (lf 11342520455)) (node (lf 3020201997) (lf 7084324435803647606824) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 1130512368188047382) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666995246) (lf 8560027923010472411158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 117660831105102) (lf 14161191059) (lf 14161191059)) (node (lf 12416491669) (lf 954857684640317484) (lf 12416491669) (lf 12416491669)) (node (lf 65426781003847) (lf 1130531060959739942) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986815033) (lf 16509747288) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 7822239225953552613400) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 123158187999296) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1130537662727225452) (lf 14832738461) (lf 14832738461)) (node (lf 3326245) (lf 8707908139066776682552) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 6420223629252828135454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736546106338197510) (lf 1130493675953225742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577847527) (lf 114358739402766) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946263563) (lf 918841537910636588) (lf 1946263563) (lf 1946263563)) (node (lf 3154468879) (lf 819747496393097256) (lf 3154468879) (lf 3154468879)) (node (lf 61028197523471) (lf 16845832248) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211025) (lf 114360215797796) (lf 7584211025) (lf 7584211025))) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (node (lf 30239992635415) (lf 864786791201767470) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 140754334187576) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419248833) (lf 1153012775078117412) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269787) (lf 8855401009271242670104) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1080987063388209230) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 82472499068936) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178821) (lf 1098987168514900038) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (node (lf 7046766629) (lf 94568603549726) (lf 7046766629) (lf 7046766629)) (node (lf 127557309087940) (lf 1071941932995690510) (lf 127557309087940) (lf 127557309087940)) (node (lf 1080992019110461608) (lf 9076734911060837531662) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 918828892453707914) (lf 963870381587324982) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 385069) (lf 963862685006020648) (lf 385069) (lf 385069)) (node (lf 132506252353741) (lf 16375832692) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 127555697705016) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47832446984199) (lf 6420178589958019465240) (lf 47832446984199) (lf 47832446984199)) (node (lf 135802505322663) (lf 8265105211006091182126) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955020955674) (lf 138001997561926) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3482023) (lf 9076626837863919976486) (lf 3482023) (lf 3482023))) (node (node (lf 8117414155484147122316) (lf 7084306414808068325404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 698139315229851656) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 140753058463832) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 8855301933377975222302) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 1044920335634071572) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 127553281785876) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 12885450816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124835161132335144) (lf 8855220876281263800364) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 64327403610133) (lf 1130531060825522212) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 127556637229126) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 92369177608216) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 117659958689846) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 1130538760359821392) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 891813887195267128) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 7084333436405832597532) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 85221278679048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 7674521151578461880332) (lf 7047258181) (lf 7047258181)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 954848888547295260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 137998105247756) (lf 15369609413) (lf 15369609413)) (node (lf 7449944167) (lf 1153035863212032012) (lf 7449944167) (lf 7449944167))) (node (node (lf 11342651529) (lf 107213658636328) (lf 11342651529) (lf 11342651529)) (node (lf 95119232770189) (lf 8855211866882985787432) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1130531059885998102) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268774) (lf 9076626829067826954262) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1220629) (lf 1597518) (lf 1220629) (lf 1220629)) (node (lf 16443220117) (lf 8855392013067104190508) (lf 16443220117) (lf 16443220117)) (node (lf 103366625961301253300994070) (lf 1130537658029604902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852466233) (lf 135255500439656) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330573028832560988180) (lf 8855301930079440338968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056381) (lf 1080976068271784012) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 140754334629998) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 1153049060304551992) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 7822176178857304195102) (lf 2751782949) (lf 2751782949)) (node (lf 15503777927) (lf 1130504671069667342) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 134149948997646) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167751181) (lf 963864884029186092) (lf 5167751181) (lf 5167751181)) (node (lf 61026049777679) (lf 100066832859176) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 16845946950) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161873) (lf 135250937036836) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537312389) (lf 5829873772398985314328) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 105564793733166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 1130517868833275972) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303352131776) (lf 1153022670682914852) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302683) (lf 6198817663272125448220) (lf 1302683) (lf 1302683)) (node (lf 499757) (lf 117661971955796) (lf 499757) (lf 499757)) (node (lf 141302345490641) (lf 90169080578056) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293509) (lf 1044949469739286608) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 878296495806578716) (lf 13221798021) (lf 13221798021)) (node (lf 3825541129) (lf 7895990176750040891422) (lf 3825541129) (lf 3825541129)) (node (lf 127557309087880) (lf 698140415546802196) (lf 127557309087880) (lf 127557309087880)) (node (lf 16040943819) (lf 1098956382189322254) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154370575) (lf 12214362166) (lf 3154370575) (lf 3154370575)) (node (lf 532527) (lf 8855392010868080934952) (lf 532527) (lf 532527)) (node (lf 5839167571) (lf 16846340214) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 17181376568) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834835) (lf 7822131139562495524888) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 1071965573368102982) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 9002947947960004640806) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777399830) (lf 8264898035527627112476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 10402988040) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 1153022668803866632) (lf 1990887) (lf 1990887)) (node (lf 3375445) (lf 9076897090125446414440) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 10134610055) (lf 10134610055)) (node (lf 1044928033423917192) (lf 8855355976573503766558) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132458639373) (lf 1130537656821645332) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057823949) (lf 7305739396888977145876) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 122889) (lf 954875276826345539) (lf 122889) (lf 122889)) (node (lf 1990835) (lf 7896026213243641315372) (lf 1990835) (lf 1990835)) (node (lf 102762974726246480931749908) (lf 140748495478820) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 65427854778423) (lf 17181491270) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7895918115861830975622) (lf 7822194189957278826520) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 7822338327135587500096) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321693) (lf 138004547862616) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 9002902921859335503928) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 7895990175650529263644) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 1130533257969762312) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 107761535320076) (lf 7315693605) (lf 7315693605)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 8855392004271011168284) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369543813) (lf 1130538755796418572) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 7674521152677973508110) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 11274616867) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 7527055300772736909352) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 1098963531296833558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436235950) (lf 936831191771381782) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675520901268) (lf 117659287601196) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 122609976533143) (lf 1130512370469748792) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693417238545760312) (lf 17181802604) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094462613) (lf 8855355973274968883224) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 117661435084876) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 76974940848136) (lf 6375989279) (lf 6375989279)) (node (lf 3391803) (lf 8707800059272789360708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 734173610880778264) (lf 2483200005) (lf 2483200005)) (node (lf 3825541159) (lf 92369580261406) (lf 3825541159) (lf 3825541159)) (node (lf 13356277897) (lf 1130512367651176462) (lf 13356277897) (lf 13356277897)) (node (lf 7584161833) (lf 828740402667782158) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552835723) (lf 13087637548) (lf 112711552835723) (lf 112711552835723)) (node (lf 855780147877691534) (lf 7896071247040891846696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223439) (lf 1269848) (lf 6510223439) (lf 6510223439)) (node (lf 141303419363561) (lf 127554489745446) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822122132367603810436) (lf 6715317487938654404632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091735) (lf 112161863598126) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 1130531062973005892) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 1062939679261392932) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606868) (lf 711654508266242076) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 123159664394326) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 9127526408) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227975) (lf 140751447720016) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 918820090991370268) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 7084369466302363254814) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302214667) (lf 1130494775867523092) (lf 5302214667) (lf 5302214667)) (node (lf 7584194667) (lf 9076842997451894620174) (lf 7584194667) (lf 7584194667))) (node (node (lf 43433863667727) (lf 105558351306816) (lf 43433863667727) (lf 43433863667727)) (node (lf 368681) (lf 123156577386536) (lf 368681) (lf 368681)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 127556503011396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 6420223625954293252120) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 105565330604086) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 140754334302278) (lf 2056415) (lf 2056415)) (node (lf 3375377) (lf 140748629147686) (lf 3375377) (lf 3375377))) (node (node (lf 999886538786652302) (lf 6715389547731715719196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1130494775062216712) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 5534662810227242549260) (lf 1925315) (lf 1925315)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 107212987547678) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 1080950779504345118) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 738675561106538518) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218402152620) (lf 101165136543766) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5435924489) (lf 1080976068271767619) (lf 5435924489) (lf 5435924489)) (node (lf 12416606357) (lf 864785691690139692) (lf 12416606357) (lf 12416606357)) (node (lf 1098999269653364884) (lf 1130511269750145062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805928259766) (lf 130855843250256) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7896026205551422750854) (lf 6715398552731947221016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 963875879145553984) (lf 12953526425) (lf 12953526425)) (node (lf 761933) (lf 17181925464) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 8707800052675719594040) (lf 3359007) (lf 3359007))) (node (node (lf 11611218085) (lf 819740899323330588) (lf 11611218085) (lf 11611218085)) (node (lf 680003) (lf 1107970729612066824) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 135249326424076) (lf 15906709733) (lf 15906709733)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1130485979371716622) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 91268994875406) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 783720904101576748) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674252) (lf 8855220874082240544808) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 16845668388) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946257) (lf 140747555405846) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1130533261190987832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914994790460) (lf 17181884534) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 101165338640532) (lf 10201186328) (lf 101165338640532) (lf 101165338640532)) (node (lf 1400987) (lf 1080980466318344270) (lf 1400987) (lf 1400987)) (node (lf 123160269340830) (lf 1152999579059339272) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408193) (lf 1153035867104346182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 918841536568459288) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 774706002561171486) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638077637) (lf 137998239465486) (lf 15638077637) (lf 15638077637)) (node (lf 15638257833) (lf 7674737325460087685134) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552966797) (lf 954870335063883822) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 7822338313941447966760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 15838961772) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 107764488110136) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447000599) (lf 8855139800492854706200) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 1080959575597367342) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 1130538759554515012) (lf 761939) (lf 761939)) (node (lf 3318163) (lf 7674674288259443916838) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 86871887822876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 138001057775643) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 134149546344456) (lf 843877) (lf 843877)) (node (lf 3391821) (lf 1153049061915164752) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 954848888547205148) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160359) (lf 7527136360068471586846) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053954476615417994) (lf 1130512368053829652) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584194605) (lf 675621313871790100) (lf 7584194605) (lf 7584194605))) (node (node (lf 86871016292486) (lf 963875879145463872) (lf 86871016292486) (lf 86871016292486)) (node (lf 925741) (lf 7527055302971760164908) (lf 925741) (lf 925741)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 135253084520516) (lf 958549) (lf 958549))) (node (node (lf 100615985488019) (lf 7822176175558769311768) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655849) (lf 1080963973643878454) (lf 3825655849) (lf 3825655849)) (node (lf 1728667) (lf 1130533262801600592) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 1153049059096592422) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 7895981168451274506268) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 891797947497889800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 7674485122781442850828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277145))) (node (node (node (lf 2751668233) (lf 10940039198) (lf 2751668233) (lf 2751668233)) (node (lf 15771984011) (lf 8855401012569777553438) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 1130504671606538262) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994217999302828) (lf 127553416003606) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 16443138197) (lf 105564659515436) (lf 16443138197) (lf 16443138197)) (node (lf 1761367) (lf 1130517866820010022) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 15570108504) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346069) (lf 7895990173451506008088) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 116561118134336) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 1130538761970434152) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 1044936275599753272) (lf 3522847) (lf 3522847))) (node (node (lf 11611185285) (lf 864776895597117468) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 1130484879725854732) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7674593209172499939340) (lf 16443613413) (lf 16443613413)) (lf 3195235))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 918820091125661724) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 1130511268005314572) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 7674737324360576057356) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 878297596123529256) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315234853) (lf 7527046293573482151976) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323533) (lf 1130517865746268182) (lf 130306155323533) (lf 130306155323533)) (node (lf 110620845065368920025317422) (lf 7305739397988488773654) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 131948912164931) (lf 12013723795) (lf 12013723795)) (node (lf 16443187365) (lf 963864884029276204) (lf 16443187365) (lf 16443187365)) (node (lf 47834326425623) (lf 1130533259983028262) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986683961) (lf 2097240) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945329673) (lf 100065759117336) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548467) (lf 131954281152576) (lf 1548467) (lf 1548467)) (node (lf 1008927826794610844) (lf 140754334613612) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162407) (lf 8781695115361749106744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 6715371534432717832222) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 747682759824424974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 9530179598) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946263557) (lf 107213927071788) (lf 1946263557) (lf 1946263557)) (node (lf 3154436111) (lf 7822239234749645635624) (lf 3154436111) (lf 3154436111)) (node (lf 100948774286038799349235726) (lf 13154607172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 127554355527716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268876933) (lf 16107462768) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 7822284274044454305838) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 891820488761327684) (lf 5973401685) (lf 5973401685)) (node (lf 17248944352) (lf 7305739405685070168100) (lf 17248944352) (lf 17248944352))) (node (node (lf 237595) (lf 117657945423896) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 15033172046) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 6789077433839769534472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195205) (lf 140750776631366) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 6715398556030482104350) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362498449544) (lf 1130534357884059662) (lf 114362498449544) (lf 114362498449544)) (node (lf 7449976939) (lf 1153035863346249742) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 963877534855512118) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583686701) (lf 1008898681950814248) (lf 7583686701) (lf 7583686701)) (node (lf 16175079633) (lf 16846323828) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837136) (lf 129754720993336) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84023517546404981246148614) (lf 7084261376612771282968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 8855401021365870575662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 1153022670817132582) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 7527028272577902870556) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1130484879457419272) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 1153012773199069192) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 140753461166168) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 105563719991326) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 1130531059751780372) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 129752305074196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739465) (lf 13087801408) (lf 1006739465) (lf 1006739465)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1071946881670430756) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896983) (lf 129755660517446) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782210711) (lf 6420241640352802766872) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 123157516910646) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 140754334384208) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 8560181064089500958776) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 7527055294175667142684) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 137997836812296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 675616915825278988) (lf 7047258149) (lf 7047258149)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 963856087936253980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931077) (lf 1130531059214909452) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 1062926485121859596) (lf 7047274567) (lf 7047274567))) (node (node (lf 756688309476966532) (lf 954870334661230632) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125925) (lf 94569274638376) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 1130533258909286422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 7674737329858134196246) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190509587) (lf 963886874261880899) (lf 46731190509587) (lf 46731190509587)) (node (lf 16443023509) (lf 116559775957036) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038939215151126) (lf 1130538757541249062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047159865) (lf 17181769832) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573028832560988168) (lf 105563317338136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 13690847308) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1130538762775740532) (lf 6510338079) (lf 6510338079)) (node (lf 3178801) (lf 8781713129760258621496) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 7895963155152276619294) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 882790748645785614) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 135249460641806) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 1080971124496269356) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 7527136365566029725736) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 13959913552) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107241) (lf 17181212708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 6198808653873847435288) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 918829986730311726) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 107762542116932) (lf 5973401625) (lf 5973401625)) (node (lf 141303352131776) (lf 891802892078989348) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1269907) (lf 6346391615862070296604) (lf 1269907) (lf 1269907)) (node (lf 499741) (lf 123159530176596) (lf 499741) (lf 499741)) (node (lf 141302345474257) (lf 91268592222216) (lf 141302345474257) (lf 141302345474257)) (node (lf 3342661) (lf 1062963868517204048) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 878297595318222876) (lf 1105927) (lf 1105927)) (node (lf 7046897705) (lf 8264925058224903012382) (lf 7046897705) (lf 7046897705)) (node (lf 127557309071496) (lf 16845537300) (lf 127557309071496) (lf 127557309071496)) (node (lf 15772246187) (lf 1107963581578280974) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301854223) (lf 13087719478) (lf 5301854223) (lf 5301854223)) (node (lf 7583834159) (lf 116559507521576) (lf 7583834159) (lf 7583834159)) (node (lf 7718215763) (lf 2097307) (lf 7718215763) (lf 7718215763)) (node (lf 16577896691) (lf 108864805060676) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 7895918115857467949080) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 864791189248278582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 1153035864956862502) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399822) (lf 8855193845887406506012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 16845438984) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 936823495189987336) (lf 1892547) (lf 1892547)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 878301993499017246) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 112160789856286) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 1130538756333289492) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 7674674278363839266836) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5435940873) (lf 954875284275494988) (lf 5435940873) (lf 5435940873)) (node (lf 12282388627) (lf 8855256905078282829868) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 140754334023716) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 13959364688) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551489900690) (lf 7895981166252251250712) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 7896125303430559924288) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 138004682096728) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 9076689898154307928120) (lf 3473693) (lf 3473693))) (node (node (lf 88255274378863047984037892) (lf 8855220867485170778140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1071941932593037320) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 116558702215196) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 140754333827084) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 675618015336906766) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 11275624488) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 783718699374067752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 1130537656955863062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 8560226081394077073430) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268876947) (lf 14228676692) (lf 10268876947) (lf 10268876947)) (node (lf 1098979476094877844) (lf 123156845821996) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 135804116066455) (lf 1130517868027969592) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 135255903092846) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462601) (lf 112160387203096) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 8855446073854818779212) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 9076428662987640897544) (lf 15101321431) (lf 15101321431)) (node (lf 3473723) (lf 1153035866970128452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 878296495538143256) (lf 4630683653) (lf 4630683653)) (node (lf 2751782921) (lf 6420241643651337650206) (lf 2751782921) (lf 2751782921)) (node (lf 15638077639) (lf 936833944174329870) (lf 15638077639) (lf 15638077639)) (node (lf 13282160193960349040680) (lf 8560117990604973473806) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95118293049477) (lf 864786796906020910) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 8855301938875533361192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583965263) (lf 2056280) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 130853024677926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 7526974227183351070744) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 954858784151945262) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 1130533261996294212) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038606860) (lf 7822131141761518780444) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548461) (lf 131955757547606) (lf 1548461) (lf 1548461)) (node (lf 1153045214564942032) (lf 127552476479496) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293511) (lf 8707908152260916215888) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 918841536836894748) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 7822239229252087496734) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 1130504671472320532) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 1153052356020912142) (lf 7315742797) (lf 7315742797))) (node (node (lf 96217938911371) (lf 107215269249088) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583670313) (lf 131952670539816) (lf 7583670313) (lf 7583670313)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 129755526299716) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 6715371531134182948888) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 918834384776822838) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 114359611883600) (lf 1826971) (lf 1826971)) (node (lf 3408145) (lf 8707908129171172032550) (lf 3408145) (lf 3408145))) (node (node (lf 999903581552459926) (lf 7084324429206577840156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 1130504670667014152) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925283) (lf 78074720927756) (lf 1925283) (lf 1925283)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 954870333990141982) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 10603839518) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1130493676490096662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 108861718052886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 663565) (lf 1080976073842098252) (lf 663565) (lf 663565)) (node (lf 16443187379) (lf 7822284272944942678060) (lf 16443187379) (lf 16443187379)) (node (lf 1098995421161226388) (lf 891803996086911014) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805928128694) (lf 134154378182736) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1253401) (lf 7084333434206809341976) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 1080969471202017344) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 1130533264412213352) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 8781587028970692018232) (lf 3408159) (lf 3408159))) (node (node (lf 95119098552453) (lf 7822239228152575868956) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 1130538755527983112) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 17181016076) (lf 16443580645) (lf 16443580645)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 123155772080156) (lf 127005338427527) (lf 127005338427527)) (node (lf 56630687948871) (lf 10403037198) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 101164599672846) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 864785690750451747) (lf 13624500363) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 95668786282536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 11141341222) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211053) (lf 91270471270436) (lf 7584211053) (lf 7584211053))) (node (node (lf 14295408787) (lf 14362894422) (lf 14295408787) (lf 14295408787)) (node (lf 31339772698647) (lf 8855256906177794457646) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 1130534360702631992) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208914994659388) (lf 6789149506826970382372) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 828746454143238280) (lf 7896161310237346398232) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 14227767374) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 1044943972181147718) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 107212584894488) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7822194193255813709854) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027366537) (lf 1044920335231418382) (lf 14027366537) (lf 14027366537)) (node (lf 16175145189) (lf 891790797451083790) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907278172292) (lf 1080959579020197934) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 8855355982071061905448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 16846258284) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347153) (lf 108863999754296) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47830836371475) (lf 85772107743256) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 11677581358) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 140754334285892) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 828753596807315494) (lf 3326211) (lf 3326211))) (node (node (lf 990878240020267148) (lf 6346436651858344083484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 1130480481410842632) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 135249057988616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457357) (lf 1062977062656868440) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 954870333855924252) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 864777995108745246) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 936833944576983060) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 101165002326036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95667109314694) (lf 1080969471201927232) (lf 95667109314694) (lf 95667109314694)) (node (lf 532521) (lf 783720898397323308) (lf 532521) (lf 532521)) (node (lf 64327135158341) (lf 90170356072484) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 17181474884) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532435) (lf 7895963151853741735960) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 12214452278) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 1071971070926241872) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 7305793459875714990136) (lf 3162391) (lf 3162391))) (node (node (lf 319523) (lf 8855211860285916020764) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 1130512367248523272) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 639588118806249484) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 9740061028098481635332) (lf 10603749406) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 117658348077086) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 882790749182656534) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 130851950936086) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 116553870327875) (lf 1543675923) (lf 1543675923)) (node (lf 12685090981) (lf 7822338316140471222316) (lf 12685090981) (lf 12685090981)) (node (lf 65426915254343) (lf 91269867700262) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913369) (lf 15838576728) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 8855220865286147522584) (lf 31337759301641) (lf 31337759301641)) (node (lf 499739) (lf 8265105220901695832128) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 140753058881640) (lf 15101304989) (lf 15101304989)) (node (lf 3178789) (lf 1062950674377670712) (lf 3178789) (lf 3178789))) (node (node (lf 15369347237) (lf 7822284264148849655836) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 9395462156) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7231952416195958210572) (lf 15906676933) (lf 15906676933)) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 8855355975473992138780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 1130512367516958732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 936825694213242892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268778629) (lf 878307491728326696) (lf 10268778629) (lf 10268778629)) (node (lf 7315234829) (lf 7822194198753371848744) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629957) (lf 137998776336406) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090799) (lf 7674674279463350894614) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 131954482479182) (lf 14161207443) (lf 14161207443)) (node (lf 16443187349) (lf 11543363628) (lf 16443187349) (lf 16443187349)) (node (lf 65426780905495) (lf 1071947981182058534) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 129757942218856) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846101) (lf 864774696573861912) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548459) (lf 963882476215320652) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1130537662861443182) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 9003056044246666379320) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 7084306415907579953182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 1130494775464869902) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 3020136461) (lf 954857689941966892) (lf 3020136461) (lf 3020136461)) (node (lf 7449468967) (lf 8264961092519480180776) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644900102929465358) (lf 16845930564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194665) (lf 129753378816036) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108257235077) (lf 16107044931) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 7896071250339426730030) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 1130512371275055172) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248944320) (lf 8560118002699601379364) (lf 17248944320) (lf 17248944320))) (node (node (lf 253979) (lf 123155503644696) (lf 253979) (lf 253979)) (node (lf 532541) (lf 16107044942) (lf 532541) (lf 532541)) (node (lf 1585320401457315920) (lf 7674521149379438624776) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227973) (lf 9003056051943247773766) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 7084333437505344225310) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476048404616) (lf 1130538755930636302) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040960235) (lf 1044913185855569934) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 1080963977066709046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 385065) (lf 1080956277062484008) (lf 385065) (lf 385065)) (node (lf 131956429430988) (lf 16509747227) (lf 131956429430988) (lf 131956429430988)) (node (lf 1153054011731804368) (lf 134152767569976) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84023517546408279781031942) (lf 7526983234382605828120) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 1130531063107223622) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 891803991590617126) (lf 3547567) (lf 3547567))) (node (node (lf 10551816850382935736334) (lf 756690504540028956) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 698140414741495816) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 1108019656671527000) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 13087506460) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 918821190637289502) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 1130533258775068692) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 134150351650836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122893) (lf 112155421147203) (lf 122893) (lf 122893)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400632900) (lf 1098968479434702884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 130855172161606) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145159) (lf 7084324427007554584600) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639145) (lf 131953610063926) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 127553751547992) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 8707755016679445807160) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 783712102304301084) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 1044920334828765192) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 90169349013516) (lf 7852630117) (lf 7852630117)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1080949679992717340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674949) (lf 1130534357749841932) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 82472901722126) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 1080956280485314600) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125901) (lf 6715398561528040243240) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 1071941933532561430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080995317913796782) (lf 891795195497594902) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190542357) (lf 1080980471888609364) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777896962130068) (lf 8265105209906579554348) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 118211661586583) (lf 140754334040102) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862694456) (lf 130857722298476) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560971784) (lf 918817892102406168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 8855392030659290234956) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 140754334679156) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 9076897063737167347768) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 8264898036627138740254) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382981) (lf 1130511268139532302) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266164902) (lf 17181032462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 11543085091) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 864783492666884136) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 16846028880) (lf 5436465229) (lf 5436465229)) (node (lf 141303419363565) (lf 114360350015526) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295474325) (lf 6346382606463792283672) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957911) (lf 7822338317239982850094) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 138001863344196) (lf 6510288981) (lf 6510288981)) (node (lf 141303352131776) (lf 8560181053094384680996) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1269899) (lf 7084261378811794538524) (lf 1269899) (lf 1269899)) (node (lf 1581245) (lf 131955623329876) (lf 1581245) (lf 1581245)) (node (lf 1153045214564942032) (lf 101164197019656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162439) (lf 1098992666073038928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 864776894858919964) (lf 1006706695) (lf 1006706695)) (node (lf 7046766601) (lf 8855220868584682405918) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 738675560972320788) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 140747018534926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301985295) (lf 918839882200670272) (lf 5301985295) (lf 5301985295)) (node (lf 925743) (lf 8855401018067335692328) (lf 925743) (lf 925743)) (node (lf 14430150867) (lf 2097403) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 114362363281476) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 86871619387416) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 1044926379995103270) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 92369446043676) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 738675560167014408) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 1153035862943596552) (lf 1892515) (lf 1892515)) (lf 3424597))) (node (node (node (lf 13355835527) (lf 918823944785068062) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962452104) (lf 963857187447881758) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947140) (lf 10403102742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 936830092259754004) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 663567) (lf 963882476215304259) (lf 663567) (lf 663567)) (node (lf 16308953267) (lf 100067101294636) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 1130504672680280102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805189939383) (lf 127557308317776) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026202252887867526) (lf 8855211858086892765208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 112163071557696) (lf 101717107875993) (lf 101717107875993)) (node (lf 761941) (lf 138005084799064) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 936849883469054008) (lf 3490077) (lf 3490077))) (node (node (lf 10773348921001831055364) (lf 95667980976156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 1130534357481406472) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 9395961868) (lf 7852564517) (lf 7852564517)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 8855401011470265925660) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 698139315632504846) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 9076473702282449567758) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 13087604776) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674276) (lf 7822203205952626606120) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 1130538756467507222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 9076734915458884042774) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 1080981565829988419) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675118133396) (lf 131952938975276) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1108007568553951430) (lf 138001058037816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 17181818990) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 954846689524039704) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 123158993305676) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 78074452492296) (lf 15101321375) (lf 15101321375)) (node (lf 3350935) (lf 936857580050448454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 819738698689306648) (lf 4630814725) (lf 4630814725)) (node (lf 7046766631) (lf 7084324430306089467934) (lf 7046766631) (lf 7046766631)) (node (lf 14027382921) (lf 1130517865209397262) (lf 14027382921) (lf 14027382921)) (node (lf 16175145191) (lf 9002839848374808018958) (lf 16175145191) (lf 16175145191))) (node (node (lf 112710479093893) (lf 918829992434565166) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071952929991475342) (lf 105564391079976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 15570526312) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 135251071254566) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30238650343447) (lf 702645109988229144) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 963865983540903982) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565912) (lf 1130534361507938372) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260675) (lf 9003056033251550101540) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 7895918118056491204636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548445) (lf 131956428636256) (lf 1548445) (lf 1548445)) (node (lf 140752589668560) (lf 129751499767816) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342663) (lf 9003056057440805912656) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 85767142006812) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402149) (lf 8855256897381701435422) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 882790749048438804) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 82473304375316) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938911367) (lf 954868679756505152) (lf 96217938911367) (lf 96217938911367)) (node (lf 532525) (lf 6715398563727063498796) (lf 532525) (lf 532525)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 958579) (lf 130855037943876) (lf 958579) (lf 958579))) (node (node (lf 118207768879239) (lf 7084306412609045069848) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 112162400469046) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 138002668650576) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 8781695105466144456742) (lf 3457297) (lf 3457297))) (node (node (lf 999903581552459918) (lf 7527046286976412385308) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 882790748243132424) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 6789041407241773760524) (lf 1990851) (lf 1990851)) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 963877533244899358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 7896161313535881281566) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 747682760361295894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218401956012) (lf 114359276273686) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 663561) (lf 13691543628) (lf 663561) (lf 663561)) (node (lf 12013838485) (lf 7896071249239915102252) (lf 12013838485) (lf 12013838485)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805122822326) (lf 135253889826896) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 13745439023113) (lf 783709903281045528) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 12885540928) (lf 106115288604825) (lf 106115288604825)) (node (lf 761885) (lf 1130534363923857512) (lf 761885) (lf 761885)) (node (lf 3440927) (lf 9002947957855609290808) (lf 3440927) (lf 3440927))) (node (node (lf 11342749829) (lf 100066027552796) (lf 11342749829) (lf 11342749829)) (node (lf 1630403) (lf 140747891343368) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 6789140486433576091660) (lf 15638241477) (lf 15638241477)) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 131951865233436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834057990151) (lf 16845488142) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 107761669537806) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 864785690951942188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 7084369471799921393704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556295) (lf 16845684774) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856913489) (lf 101166076067876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657349) (lf 15033720928) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 100067235512366) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 1130537659237564472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 208914457788476) (lf 8560036937906308562980) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 101165338640520) (lf 8855392002071987912728) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056347) (lf 1080981565829988430) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 81372987424776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 1062958370959065158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 954846689523949592) (lf 13221568645) (lf 13221568645)) (node (lf 3825541157) (lf 7895981169550786134046) (lf 3825541157) (lf 3825541157)) (node (lf 15637979273) (lf 1130531059349127182) (lf 15637979273) (lf 15637979273)) (node (lf 15638241449) (lf 9076689875064563744782) (lf 15638241449) (lf 15638241449))) (node (node (lf 918820095354028164) (lf 11678277678) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3154485289) (lf 112161460944936) (lf 3154485289) (lf 3154485289)) (node (lf 15101206733) (lf 15973179502) (lf 15101206733) (lf 15101206733)) (node (lf 141303419314385) (lf 114361557975096) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832446984211) (lf 6198817661073102192664) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418983) (lf 8855392014166615818286) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 936857584546742342) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873428) (lf 6420223628153316507676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 698136016694919176) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 17180983304) (lf 1892581) (lf 1892581)) (node (lf 3490125) (lf 1099005860212703320) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764917767) (lf 963856087936163868) (lf 4764917767) (lf 4764917767)) (node (lf 101716168319113) (lf 7822284265248361283614) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 1130517865612050452) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 107762072190996) (lf 7315693645) (lf 7315693645))) (node (node (lf 95668115988618) (lf 12885426211) (lf 95668115988618) (lf 95668115988618)) (node (lf 925737) (lf 7822203208151649861676) (lf 925737) (lf 925737)) (node (lf 64327403610181) (lf 137999715860516) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547861) (lf 114362497499206) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145171) (lf 8264898033328603856920) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543145) (lf 116560447045686) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 1130534362313244752) (lf 1663131) (lf 1663131)) (node (lf 3375385) (lf 7674728341350577111096) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 94568469331996) (lf 352291) (lf 352291)) (node (lf 141300197728441) (lf 936833943771676680) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 1152999579327774732) (lf 7315726437) (lf 7315726437)) (lf 3391835))) (node (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (node (lf 3020251173) (lf 131951999451166) (lf 3020251173) (lf 3020251173)) (node (lf 112713566560397) (lf 1130511268676403222) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856700463) (lf 135249997512726) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 116561319460942) (lf 10134659219) (lf 10134659219)) (node (lf 12685090965) (lf 8855355984270085161004) (lf 12685090965) (lf 12685090965)) (node (lf 48934106488855) (lf 137999850078246) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913337) (lf 15972810840) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 95667712540696) (lf 48929945346057) (lf 48929945346057)) (node (lf 516147) (lf 8855401031261475225664) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 140754334580840) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 1098979471933505592) (lf 3195173) (lf 3195173))) (node (node (lf 125905692565637) (lf 7896071240443822080028) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565911115702338) (lf 10403020812) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676901) (lf 7674674273965792755724) (lf 15906676901) (lf 15906676901)) (lf 3342691))))) (node (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 112160655638556) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14295867589) (lf 1130517865075179532) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 8707800028486463782924) (lf 1892455) (lf 1892455))) (node (node (lf 11342520453) (lf 918841537642201128) (lf 11342520453) (lf 11342520453)) (node (lf 59926403915789) (lf 7895981175048344272936) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 1044920335768289302) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 828744800714293270) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 639043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684927125) (lf 7896161321232462676012) (lf 12684927125) (lf 12684927125)) (node (lf 103367511432038939215151174) (lf 1130534359494672422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597305) (lf 134155988795496) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846089) (lf 7822284261949826400280) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548443) (lf 1008918473160114252) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 9076843020541638803512) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 756691604051656734) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 828747553117241358) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 130851414065166) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167620109) (lf 954870334929666092) (lf 5167620109) (lf 5167620109)) (node (lf 7449468943) (lf 8855256902879259574312) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 13288824902) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 130852890460196) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295441557) (lf 16107724912) (lf 14295441557) (lf 14295441557)) (node (lf 93696104703966975552176150) (lf 8855301942174068244526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 936856485035114564) (lf 6510288983) (lf 6510288983)) (node (lf 17248813248) (lf 8707691955289546227748) (lf 17248813248) (lf 17248813248))) (node (node (lf 1286299) (lf 131951596797976) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 8855401042256591503444) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 675614716802023432) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260741) (lf 1153056757825585222) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 7822203200455068467230) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556637982856) (lf 140754333843470) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726091) (lf 1071934784022446094) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (node (lf 7583686697) (lf 11274928168) (lf 7583686697) (lf 7583686697)) (node (lf 1728595) (lf 16510050422) (lf 1728595) (lf 1728595)) (node (lf 1153054011597586640) (lf 135252279214136) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 87421443301523) (lf 711652309242986520) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 8560226090190170095654) (lf 3178761) (lf 3178761))) (node (node (lf 10551960965571011592206) (lf 7822176177757792567324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 1130485978969063432) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 9076626821371245559816) (lf 1925351) (lf 1925351)) (node (lf 3539279) (lf 140753998102616) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355786375) (lf 878296495940796446) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468516) (lf 7822338308443889827870) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59929625468997) (lf 1130534358286712852) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307900154029) (lf 135249863294996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435940877) (lf 112163272900684) (lf 5435940877) (lf 5435940877)) (node (lf 1466515) (lf 7822239236948668891180) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400632852) (lf 1130538757407031332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 135253218738246) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 7527046284777389129752) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 918839882334961728) (lf 12416639129) (lf 12416639129)) (node (lf 794717) (lf 138004279394392) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 8781541992974418231352) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 7822203199355556839452) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 1130531058946473992) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 10469621788) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295801989) (lf 1130537656284774412) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 7305586271203111387150) (lf 7449927751) (lf 7449927751))) (node (node (lf 80396297311661228071944203) (lf 1080971124227833896) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130303739076749) (lf 7084333443002902364200) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1130534358420930582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957436268718) (lf 1153030366324899862) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10182981044251920580612) (lf 14228414548) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675520901284) (lf 8855401020266358947884) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 135804116164759) (lf 1130511270958104632) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338057388088) (lf 135255768875116) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 84122774184073) (lf 7896125281440327368728) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 116561923440716) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 140754334695542) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 891820484265033796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 116561319460899) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 8855193846986918133790) (lf 57727112241189) (lf 57727112241189)) (node (lf 15637995717) (lf 891797947900542990) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 7674674275065304383502) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 11544059948) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458745999) (lf 7822284270745919422504) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192783) (lf 720923) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 11140792358) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408773) (lf 6420169582758764707864) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 8855355985369596788782) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 1044942876092203076) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 1044925280483475492) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 8855446079352376918102) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 114358336749576) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 1107999865461997648) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 878307490923020316) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999369) (lf 95668115193886) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 747682760227078164) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 9003056021156922195982) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750407) (lf 918841539252813888) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362444841) (lf 117659019165736) (lf 4362444841) (lf 4362444841)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 13154058308) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 6346436649659320827928) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 8855301946572114755638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1130538759688732742) (lf 1827019) (lf 1827019)) (node (lf 3457291) (lf 1107976775717814310) (lf 3457291) (lf 3457291))) (node (node (lf 855771350710796430) (lf 6420241642551826022428) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1153049057083326472) (lf 1990891) (lf 1990891)) (lf 3539285))) (node (node (node (lf 11208417415) (lf 918841536971112478) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 1008893184392675358) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 16845553686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218402152652) (lf 8560226080294565445652) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 106505) (lf 963882483530252364) (lf 106505) (lf 106505)) (node (lf 12416606373) (lf 7527136367765052981292) (lf 12416606373) (lf 12416606373)) (node (lf 990909030104334484) (lf 882796796832153638) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805928259798) (lf 129756331606096) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7896026205551489900678) (lf 94568200896536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526441) (lf 954868679756595264) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 138005219033176) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 8560226100085774745656) (lf 3522845) (lf 3522845))) (node (node (lf 10773348923200854310916) (lf 7084369465202851627036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 1130537656016338952) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 129751768203276) (lf 6778560549) (lf 6778560549)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 698140415144149006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 90169483231246) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 783720896249823267) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 7895990182247599030312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806791) (lf 11007123492) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946281) (lf 1153035863883120662) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312403) (lf 14362632278) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520786580) (lf 819750794927980590) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 999917328870719638) (lf 1130531062167699512) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994790492) (lf 135256305746036) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 84122707067016) (lf 1080947480969461784) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056371) (lf 131955086458956) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 6789041405042750504968) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 9076734941847163109446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 918817891968114712) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 7527046288075924013086) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995657) (lf 85221681332238) (lf 15637995657) (lf 15637995657)) (node (lf 132506789404841) (lf 9076626824669780443150) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835717) (lf 107214061289518) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260750) (lf 918826688195428392) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 16846225512) (lf 6510223437) (lf 6510223437)) (node (lf 141303419347177) (lf 17181229094) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 47830836387863) (lf 7895909108658213191704) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 1008901980485697582) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130537660042870852) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 7305739406784581795878) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 8855148809891132719132) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 137999849668635) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 130851011411976) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375437) (lf 9076843033735778336848) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2617368583) (lf 107212853329948) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 100066161770526) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772246155) (lf 1130511268542185492) (lf 15772246155) (lf 15772246155)) (node (lf 7584194637) (lf 6789077440436839301140) (lf 7584194637) (lf 7584194637))) (node (node (lf 783713206178758790) (lf 954870336271843392) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834157) (lf 7084333445201925619756) (lf 7583834157) (lf 7583834157)) (node (lf 16309182611) (lf 891802896575283236) (lf 16309182611) (lf 16309182611)) (node (lf 7852679253) (lf 134153572876356) (lf 7852679253) (lf 7852679253))) (node (node (lf 118209782161559) (lf 756688305516773400) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772715033) (lf 963870381587415094) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056403) (lf 1130531063778312272) (lf 2056403) (lf 2056403)) (node (lf 3522833) (lf 9003056034351061729318) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140077751713934) (lf 7822194192156302082076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 1130511267736879112) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 7305550241306580729868) (lf 1990819) (lf 1990819)) (lf 3211609))) (node (node (node (lf 1122313) (lf 1080953531370700830) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 1130494776001740822) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 10067050518) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1225023080049508360) (lf 13690830915) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16443138213) (lf 8855301941074556616748) (lf 16443138213) (lf 16443138213)) (node (lf 1098999269653250196) (lf 936839992360697894) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1112522164304265398) (lf 17181573200) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301653) (lf 7822203197156533583896) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495894168) (lf 8855392024062220468288) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 9076734934150581715000) (lf 3473695) (lf 3473695))) (node (node (lf 15369314469) (lf 7527136358968959959068) (lf 15369314469) (lf 15369314469)) (node (lf 1663171) (lf 140754333794312) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 738667310608580620) (lf 15638241445) (lf 15638241445)) (lf 3162467)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 6346436652957855711262) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664488512300269574) (lf 738675560569667598) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 108861181181966) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 878307491996762156) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7527091329569755938856) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 12349300792) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584211049) (lf 108862657576996) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537345173) (lf 15033172035) (lf 10537345173) (lf 10537345173)) (node (lf 65424767508503) (lf 7527136368864564609070) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1130538758749208632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 8707610890496253411364) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 101165338624136) (lf 116558433779736) (lf 101165338624136) (lf 101165338624136)) (node (lf 9224227824150015983770) (lf 14362001486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 666607517547266056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 1071965570348023878) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 963877532842246168) (lf 10000375941) (lf 10000375941)) (node (lf 2751766537) (lf 8855211861385427648542) (lf 2751766537) (lf 2751766537)) (node (lf 15638077577) (lf 1130533258372415502) (lf 15638077577) (lf 15638077577)) (node (lf 16175145129) (lf 936826793724870670) (lf 16175145129) (lf 16175145129))) (node (node (lf 918828891447050372) (lf 13087653934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362461229) (lf 954855485617061928) (lf 4362461229) (lf 4362461229)) (node (lf 16174948557) (lf 16846274670) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731837160) (lf 12348751928) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47832447049751) (lf 6346391613663047041048) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 116559910174766) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1130517868967493702) (lf 778315) (lf 778315)) (node (lf 3449251) (lf 8707691956389057855526) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 6715371533333206204444) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 1130481580922486792) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 1153011673687425032) (lf 1925349) (lf 1925349)) (node (lf 3539277) (lf 1108013059601662040) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4765048839) (lf 1080971123422527516) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160357) (lf 7896071241543333707806) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 137998642118676) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 9932832788) (lf 7315497005) (lf 7315497005))) (node (node (lf 95668115988614) (lf 12886237248) (lf 95668115988614) (lf 95668115988614)) (node (lf 925761) (lf 7895990184446622285868) (lf 925761) (lf 925761)) (node (lf 48933972254741) (lf 1044925283906158628) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615636) (lf 13288276038) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100615985488007) (lf 8855193843688383250456) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 8855401025763917086774) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 1130537660848177232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408153) (lf 8707746009480191049784) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 6715398554930970476572) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 1130517864806744072) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 8707529812508821061644) (lf 7852597349) (lf 7852597349)) (lf 3440987))) (node (node (node (lf 10268778631) (lf 878296496611885096) (lf 10268778631) (lf 10268778631)) (node (lf 4094009381) (lf 6420241649148895789096) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323589) (lf 891797948437413910) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995278) (lf 17181098006) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013707411) (lf 117653516173379) (lf 12013707411) (lf 12013707411)) (node (lf 16443220153) (lf 112161729380396) (lf 16443220153) (lf 16443220153)) (node (lf 65426915254295) (lf 1044926383417786406) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 16375513176) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846103) (lf 7084369463003828371480) (lf 48932092846103) (lf 48932092846103)) (node (lf 11584834534455200006170) (lf 117660629778496) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832803997) (lf 1130534364192292972) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 1107986671322464312) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 8855301932278463594524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868503918561476612) (lf 16845471756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443547845) (lf 8707691942095406694412) (lf 16443547845) (lf 16443547845)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p31225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43ff5103854a0822880c5cf0dbd14761f585eb09ba100a28dc51b0a9a147287fc4cd0a3143f626f8402a1f70c9418b50f98c261414211474b80f60d363f3874a86970d2c1c5834ca1ef00dc37a50f585d21b7a18bc1db062d43ce004800502cd43c60028168a147076c11b8209214601ea18bc60d00b6082a189c31707060c4a877c57721db164c2d7504380e6410a875c1510b2e1462874c4bd21c905be0b78e5b03063afa0b7c181030e397a0b5c16f002205aa873d0e71cbe3afc0bb8e76a1cf439c72d817f1ca9439e0c281791ce143962bb85ae8cf302bc7f646758cf216fc33a50e3897a15e424a50e1a1c2265c2568990a1c312e4259898ca1bf1c942da4e4f8c8a1a2a722c091017508961e783d1044938d61e683449c6339147184e3381fa05a2718ce311c661c1471a4e459c8a1c2c3838e489c8b39143848e4e9f6b3dbc7b986971ee13eb63dc88230f852e1e25984bb09722e1a7bacf751f6a3ea43848f6e9eeb3dd47d687071ed93dd638587051ee94376365901ea1b70f2c7ec50d9825a0c4286bc09101b5435604880d68deb024405f46f38de6172437a5005835240142af50c982324322869c1e321a318a411250cf87924162866c38d052916de1f985770af2105a2dac5b70a8616d2865c6e7130543262bf8fcea18f0a5414e82710179431637886ef0686145a0dfc1a7037d430e2ca85aea183024405e50bf835a069c05e50bd899e1b4285dc09101b142e60f28271004142de30c8688a16b0c7410550b387920f7a858c0130bb13f1630b842187da10827c6cf8d0e0e1c147bf4f8d9f1a1c2c7e250af8c461a22856c3ed00be108a855c2e5073d42a637e86fb1ef1429e0238130a14b078c31285d88e731e1c39c87b30845428e34787469b2703cc07a8d928efb1df4850c81d0e91427e3198209213b1a3c3ff478b90361e2a84dc011002e036284cc6f91ac1425e13782b0a12b139440cc8250f9b20643e650938bb21c4c366855ea1231864320508f83b240ec0f7508b87460f6240bc8250e1a1cfe39f88169d47159c38b440187d610023d6c81b0f593a6e74d8eb104523a8a74dc241046a3a6a0f5c1d903d50a3635685f90ce219bc3928723075e15e484585af051a15442a980df1fce4074179839e9963331c65886ff196942361f585e10801422e39283af01be3f9c80e826f06060a4a844c26f012e035a843d08701e6039471050879ba603b46f540c581fa04c2060c0c1000e0312348c3cf0d2142162be84070919420e0d283c3026a0722840c1a5078a03440e5453b8752197c38e44758fe21fcc3cd41d38352074a238c4710a7611d2285c50b0faa1dd21f4c1a30b4213840d843e787d20e041f34733802e00442cb80d88e63000c3998730885701c4215476190321d82215c3f50a26189c215507f83c60cd412c8222a0fb178c0f5507b8c3e088a7a0c2ed073d3cee79d86ff1e813d3e38587011e9d41e61728346a0ef41dc7b68f6f0dfe3dda83bd0771f521c0c7db50778e161c047d7507581fa05b2728d0751ca2392c3858e36a0eb41d472287011c6141d638186ff1c6541ce1f981e100920082838c4cd0abd12162fd8485082d41be13782929013206c4044c41988631042af480f8f0220023d4c7e70f511e0640e877c8e7b1cf43c0409d835a02723ecc80f0fb141b6311862b056541760f980208e8b1de42d187450fe91dc682e8770a0d7191434450698c52088a833c1e3044941960818166a0c703f40b35061897a16ba3b6c57b0ed9417e1db81bc8f831f0482ec82d0fd1416e09581190041049608a81250041416613782b6837b15fc0de50578afa13ba82ac62720a70fd42155051a07e168a827c3f50c5610aa826c1e30c560892825c579097a123281ec1a72079412641687c08eb3203c3ac4805902a2012823c6cb0dbd411640e87a2a08718ac1115041900a20543d247d1905a1f423e2c7670fd51d063a087c4a07f20843f547d58e7e1f5281ec3b1037d40ee3d487e70efd40e61d79012a06f1e8c40e87d69fa716047e9503582a20672819c7a3103a2002818c1a9035a0362817c26f056540b62de86f0a05740ac38287071d7d40ae76087091df140a67628eff0e163c1a813c5c90b9e1a22812c5bd0b7e1a22811c7431051408604f864f2025407e31086f09ff30e9c7fc501d875e0f7a80dc37507bd40661b88fd6a02f0d3c15dc393057502d605a81bea02b07940f3839ea02709bc14c50118dfa1bec75f500f8df61be477c500d9fe20f62805c7990ecf208c3b3500983e2401e1d98292a00b04140e9500387ee0fe42af50018992142a7ffc0b703f20a6a7fec3591d7d3fee08486d309e13fe62ba86590e393fde1728ff584de0ecc1cf4ff3834615d40d84ff190421e627f7c3b5023e3f3a7f6c3b5037d3fae1b6819c9fd315d438d47f7824e067a348c1a9029e074a347c81b0f05037e34785c70d21037606e800f01bd1e763a2879c8e5f1cbc3fb85ba9fcf0f243924fe581fa00820eac1a903a93f8e26684f09043208c4104fe180c203627efc7971fbb20b43b84fdb813e0a627ecc36f1faf0eb41ef4fd587660a527e9c1a701721db61db81be8e871d0c3b64fd18b12168a0dec1a7024206f27e7c1a703793f360d18569074606c27e5c1a50b160efc0e445a78112067a2d2c453091514de2d385370b49) (ReplayFast.packedGroup 6 0x100a8f7c24123db17bc0f5903ba076100a8f5c61f0bee47a611182211fee07fa8f3c3af07be47961c68298a3c7180c0ff51e180c6064c04551df823e47761da85811f9d476e01a85e30c6620048228781080207ac22d827b21ed476601a81eca13b183484e51d78c1a08ec104449580a208ec8af448f891e151c24a51a18d1e44dc88e80172341475630b805f054a125c81451b3806646ca89bc61700be1a3c89b8208a3a719b436051d1855a473e31290669e9f0ab47a751cd80ba445a8e5c36b07bd47262d0874f0fd5471e172830ca38b18a4110427784ee17628e1c4eb082d47062e3866ea37346e470b51bf87960f928dec57721ca153427751bba04a42428dcc0ed1d4146de30c85f10d5619028dac461211946ce26f83fea36317c432051af8ece3f328d6c32d02d946ae18284eca3531e4c3b251a78c46414a8d2c57709dd431602b90c4a13b453c354909ca34715e424551a1863205b28cfc11b020d44660179118a33b17ac201519b8272108a8ccc5e11025465e1518208a32b0ec47e751938796073a8c8c2e7020d3fb626f91889e4b186c88f4f1b9fda3c9411a8f1aa2234444211518f8afa3cb6277855509193cae2a785ae9e473cb4795870b1e45463622a809ca02f0f3480b509da13a44d28c4d1350bc200cc4009045080545be3058420a29f015c151860d041144d62f08632a21f443c88e511988c6423287cc0590c2e0a8c814d0291f8943168c48617054640a2854d02722d5428e39083e6a13f16540ea507d8c3241aa815c57b037540a63da878904113fb612582311e393d3e312822080071d64001414382f2050a1f4c56907d13cee31490c4905b01448514823834e3fb2409c60d213d1ff62ee916e8553183c154473980be1ce2146c64505191fee7a78f3a8fe740ac81447f18d36453a3f3c05122311f9602f91348fc70fb487c47e18df242a23cfc1d920f906c60d181b0838b06940e241cb834a072a05ac581016907be0ec81ee83db07640f641b3834606ca0dac1a303690ff61f583fc87ff0fac1ff440587d610120e4c1a50391071e0d281c6841b076c106420583b60812211c3ed084508260ed8208840f076c103441f87da107a3bcc79f0ef11dbe3cf876e8ec71e7c3b147578f3e1d5a3c8c7f30f211ef63f987f08f2b1fcc3de473b8f2a1cea3a6c7950e991cde3f387368f671f9c3d9408f9026023a3ddc8130f751d5640987548e9f208c3a7473590461cd23dcc8230f711e4e41687928f1b20b43c645bb8ffa16ea3efc7fb0b7515063f285408fbb1f7c2a047db8fc215023c9c7db0a811e463f185408e9f1f742a0437f8f260dfa39ac79106fd023e3a7808e80071cd400147378e6e000a39dc73b0005462e2e78670a313185c02f84990841451e02c9146a30f15ec861511d80be4472112c1e3044942f638990bc9f8b017c7e250818b22420280ec3c9203912161f984848edb069c3b641078356041a368c7130da108860f18220843f078c10f445987ee11620dcc1a7037106ee0d381ba8383069c0e041ff83c207fa10ec1e30439105e1f984168c9b1c5432641d1835207420ebc1a903ad073e0d481ce9fd30eac7f4506980de41a283fc06f20fd4136039904ca30b0e4c1c68346a307133428a5181828e00828bfc6950d1145f612b9042853b0be41cf4297852e0e1414e517b80ce414a8bcc03321f9427e11a909ea2ef19143375175811600f42204ff7879a3fda8b9c06504ae44b23c4c7950f1145c63ff915ca2df092c8a9432b86560e7a8b6c621220e407a8b5c6210ddd427e0ed82a50d3e427a8b4d09d0c65459e045800701b541a60f1834320d119e62c08678a25b078c89651658fd61f2e41187caa2bb1a5c31950fd87d6178487e511787da4572827c073209d100e1f584028417076c10542a983b6451c1549116a2c7188472750d180de078c1a190d0a2c317e4823504383c6410a8afc025030601ea8aec4fd0845440e0ed9102a0870cd4821515b812a157a8acc06d20a5455e2f086090d3e18ca896c6292259455631486ee8c8f191c2af51538d4a18ca8a8c7a300f520562be84f0901b2054406514f850a179c235913aa29b09d4158478f905a1e3c1bf514b81f605e426f8033021d45261d98314a233076c11991188e7313f439c51478c1e1284210473987da08dc30b8739063644728a2c6cb0de1450e0f19042a0f7078c83d44f78072022a279c4f30a8a13da89ec05f22791e2e30d86408f071e2c3c15141870a0ac240dc3c7068a0e0c1ef41438066137c07d840302861d6e3d0881b0eb544fe17e82f1073d44f688a910f0c290a4614886708c2b076c30a513b8c86198289cc5cb0b9a008289bc29f01b544d61f6832521f24474887d10f0f6511f6243847d0abd20760299114867b0cf41a0839e8ff320743fc85ba8447078c11151338f661a0c3f38810a16b076c02886158c2a42d2898c6450ce544be1528682a25b0cdc111512b87d600a42015075832241d2894c6ab0c321a32893c6ab20d54496880866ea2471d9c3b950a184ee0e7a3d1d0a10f454486014851ca23f1b2c377511d83b6185c105507f8c3e41fa88dc6190d2544661518208a22f1ecc8878208a22b0fb430984fb0845444e27c86f2a22341143d7510f8fce1e1a886c54f0915442e310901f0b9e1a2a884c6210dee441e2e78692a20b)) (q (ReplayFast.packedGroup 6 0x32c263ac483217d31c61cc838f0352187c11091b7183642ec15b4c49989e31241138cff010a44e42f881a7035a35949934c4f80fe31261138399071e152c2ac8c4f1a860184032806700c60ac463a8c1718fe08d411482a3190e31c48db83010606323421e8c49192213d42508c7b25c7138c5994d43844e4c9c697c037011533ee14792e6989f313c630c005006e4c9a627ccfb18c234bc6a1806100ca019c97e8c4f045246e26b2c641217e19b405d4d43844e022a697ccfb1a5e4c5c0f192e29a5f01949714cfb844e17f40ff828f1835318621d8133044e154c2a58559011610fc21a80650a2e4bf42778c4f046a34bc6308d43267e3592627c5590a9613bc2a981330a2e33ec6798cef189e4cfe27e84df02f2266a3d1c7a322bd4cf60218481217d4cee1cc8387034e06b405e80c100820a5299cc1ab035a078c0398020a66f0a542ae81a70a9606b406080bb0086122a99ac5dd047618ca999c57507561c72998cfdf07b1484e0399212a65f15d438e532da25a1462995c24d196933fe65a82351935043e119824d19fd000e001810ea6531acc06f4c1ba64e2ff407280ef183601845e4532797fa03948188c1aa64b118c991c02f050217bc975d2eb03d54c8601685e323f14c7e0538a82a5cf00ec973531d8d6e190298dcc97047a327a98ccc9b054a32f2894c64522514c5e0d581ad07e600f401052e987320e3c97453158c32449a989c61f0c814ba615992e8a61f187c9875311870e0e3c1ef530f84b21902986c4a108662f62985c6af1c9d41f6357907ca613013461b51318bf644c2983c33504d900b6120802ca60b188c835513188fe44c2981c05308454c0632290a4a5ff0fcc1fa8446a5fb06ac0d3854b0ab246ac09852fb83f20a4a97cc237030e01ea89cc1ab035a44e297bc61d08854bae975877ea5eb40c460a52f3835a06a4070c2ad01c1334e0d581a902e606040ba8cd318e20cd40b352f18b164aca977c46b08014bb630f82208fe31fc440392eb8f521002682d2eb054e0a8c68252eb8aba154c2a5855918460a9462052e9835a06a407052e7835606b40ff81e10b860082972c3bf07b14b8e970843d199f333c114823f179d333e667823317994b869708241046a333a970ccdf045233fa96fc24125bb47e43cf52db80be204a916c137038d19a63158073245902ae05581b28cc7198c33485d8a5b30fe41fa8516a5af17ec2fc84ec8c931c54324855ea5ab07940f182b0a5a7056c0b08020a5a3133427752cf84ea0ada966c3f307ee122a965c3cf0b2e058c0e952c98896110c30e9052a58f15a495752c58b2e05440e852c38b2e05440e952c1879e057c0e752bf8ad24abc3e285a0a57b12c42c492bb8ad24abc95cc7c50b454ade06584b103961dc429b47578eae1fd295ac635084a1102959c1cb25631dc42d052af874e02940d952ad8b16298a898c6af22614aae10782b4a1eb132429284e6857343d418642b585720e3415a5297876a4a5a954c20f06954a9e09084eea30b461415952a582aa0672951c57b1fdd4a863dd8776843f18a410f529f89aa041a94ec3c920354a6e035821ca5031b64264928110494a6639183e6a52f047c0dc52958bfa07fa931c10924c54a4e1e49018a52315c438e528f813e4a3a921c57724854a3e08481b8a51b083c159528b8ac614b42ce52898a5a139a29dc5710a754a1e2278472a50b164c2d952838a7a139a940c7cd09cd49fe10b8e34a4fb19ac33285d8a3970f1c8e5527b9056493293cc1f1061949de1728310a4eb1e44414527389e2155424852718f2a11b2937c625043d1f3e3b787ce80fb0dd403e819ca4db0eac2ba926b8c9e1c72934c1f1061d499e1d79246a4cb133428b52638da60c42930c44f0949497e7958490a4bb049c188525b80d60082348c5950d2149662938536a4af027c3278298a4ab192c22c525387260a52928c4cd09d9433686683de836b027c0da524f8ada1b6438d524d8db23fa2925c12d1f9d49263e684e4a48f0f241f252458af64652921c5930b6149062bb85b0a47f0dd41f3503d8f761daa3cac79510513f5e41387bb08e51cc61e383631fad114610782b086ff1d0425143238af640f2190c57b037d09fe3aa877684fb063c71941d98bee04f601d81fe811f07641f687490e8e1e0434787ad03d64474210842304fe09f41918321027a0dfc3988451011d3f960348fe48f93185c10444e98f261f2427451d180d6474291ec2ad01b548ee014818722a2147287ec02522be1e8c87e519d89c6467291cc69501bd48de3a087da9e9f01ac7a7523587620f7a919c02523e148c62f791d8a45f165c0ea522d8c0601248f4522b84423fdc111522980de0cd411152278a22414a016c5e3005948963018049082d488e014807aa0870944821521f8bc2487a910c5ef080207ac22d827b0de9487e20184010ad6132490ec4730f761f6a8f5c25523d5440e3089102a43717bc200445388a6193290cc2e50691485e0349136a42b137c8f652138c560882908c0650115483e3548632a41b10048198632a41701840489136805b00b414081eaa41300cc0f6520780b60c6c105520585ca0f341a452038a861462900c3b3202547fe0a58106a3fb098401d806523d547ee2fb81fea3f31e044008632a3ef15342d751f5806a17bc8f891f38f561cf40f651f189be) (ReplayFast.packedGroup 6 0x3136227856b0a8130ee0a783cf068930de1c98383185f07c414a4c2b85660adc048925a983f0ecc929830e97eb0e949274beb8aea06ca5f0c4fb1c250df605381b2865300a42f0860b065201ec3a48747208a1eb4201852326050ca630580290bc214c4295911108050c9e194837d064d1a063218680844b18ac8298597044a074a5eec05123ad2f663c0923097ab011c8e14bcd8c52088a5e0c0350bde100a0d0c1ab035a06825dec5f922491e268b48208855311fc33742218a0a2d82070c0e104420aa45ee878901da2ef2407c04308950aa63c480e104422f8460d8c3b19720e640d3838f09060aa4158880f17b20fd499c842d004600fc0208bd517822f3406084df04f647b2407c22117d61e241c782a925aa203c60d841917e206ac0d692ff00412fae65c878907320e3c15482b70d5e191460d8483178b17c433742a9901e1e240708221183630ec65c82a9178a1ae430f8c2f1c9e306c21c8bd5179a078c5de8be1035606b45f582a7261a22dc8fa8021007e2f025e2c2a903c6203c07082210f122ef45f08c1b18762f945e28beb054e1a7c3048bf517b20fd499c842d007e2f547f68bc097eb06ac0d68419094222dc0108bf18086111a5e2c2a91972189498542a9901e03841108789177a2f8461d8cb9179e0a8c02b8bc517b21f243c387b3055244545f58bf10d5e458a5e2cbcf085a31345ea8beb233210cc5f2480f983632e40028c748f13306c65c9031000a31d40708221206201b45ec8be100d22f140358bcf0c2e012c61d8cb917ba475488b87e517d61ed45f887890c421f2414f8c9117e908864079327035242ec407932718c232e411090bf091206b40d380bb04f6116c63a8c3b186e31fc60f480f98c232e4033806500c2306c40790bf044212248dc81ad034e02ec13d90bf08b630ec6158c7f8bde31fa620c5ef006a3102636c13518d930ae6918d2719de43146154c5580be315263fc03525d5316e02f82a8988347cc8ce4c379a4e03b46154c1f9d4203b460f4c27806a17bc0f54c238cda02f2110c1a7035a0a3c05d40e1844232e460d8c7501c2306c6138c23035230ce03590ba985f09546274c2787320e3c0d482b301ba308e07a8c3281c3038430c8c22982b0054858480f98ea306a110c005264e0104021802301c230ec1cc838f1882203c30f8c3719620adc1108259185e014c6138c15030231fc03d874b0e8e1eb46464c15800a4c9c01f8c14984f03a4613474b982e06043a5877e985f03a46174c3781c2203c30f8c23a24e32e2407c80f1972038498a800525d203a4611480f988200140708c3b19720804028880f20fa4ba46828c370e8e1a3c88182090c2e352261bc005264e00fc011807b01d230540c18c3698ab185c8144c4181c210cc407c005264e010401f8043187603d44074c178bde4822407cd2718b63a848fa8d5283430784020802081c332d460d80771972069c0d680e107ea03d440780230052009c0129339193e0684061842d051e3a82407c0f501c2306c4078c171882315460b83f526724bcc0218c7e9883306c07080f5101e305c1fa8c412672010c64b4c419836038407a880f182e06ac0d68c9720e610b47508d5b19ee178c6204c97a06231fe0748c2a982f32e464f8005217d203e07a80e1183632e4407800500da31d4619480f901e03d40708c1718ab31548188c3298ab32e4626c399071e1a3481882b0982f203c2f0903101d2308c60b8c4180a2204a407c0f501c20fd460d8073267200fc07492f5189a0fd499c804100e6178461d80e9182e3104304869f1002200c8c48781069a137c407807b20624c22626c3f52672010401f807325e630546268c3381d230ca626cc3b1972069c24180c104f603a460f9215186d30560748c149883455c60bc55d0aa6152c2ac90311881203e0f68cd28343335462a8c4f060209aa070cc1b00ee068407080230052009c012880f094e1122407ccb9034e06b464f80c3051e335462685fb082e13ac63f8cda81c330ec65c81a7035a038407a80bd18ea02ec60b827b051e1eac4078ea0982f116c8468c9e81c332e461d8005007e305c667845b01c2411484680f5193d305e020803f000a30ec13d80e10f021e7c64b40e181c206ac0d487490f5e01ec0748173194e182c21184f9206205a460a8175182d03860d681a900a601440268cf301c230ba667c1a70181203e39e879e8343306c65c855d0aa6152c2ac80e901ea203c0d08c411ab631d4658c005206106863058c3b1972069c34f81a1193e42fc06080230086010413d8cd50bc64b720d0c60b00a6027c61d81a10052455c40087ff208a1eb42108423093e127490f480f987632e40d38d491a7a120c63a933d0182008c0208d2304f6335c8ab880f0f3d327e24184891a4d326e22d908c8fcf185c3f34c918c8a1ab43454c8d983e451c671468d8c8a188c357868c9893414438e4c3b9972089c6468c491922313c993810f00d630ea648c24d047e337a624cc8d1892089c60d8be5189e09045e64c3b991a09340748c3a991b32341138c1b189f01046274c8d9892089c667861f191a321c5fa4c8d9892333c113823f0c3e33a4643c5f1263931fe3828ce498f7055c0cc4c71831e022a627c5fd051e07fa624cc4f193601946248227264e33ec98d4c4f989208c464f4c49844e313c6248c71225a))) (q (q (ReplayFast.packedGroup 6 0x6a41b1837104de2b44914821b0c3e4bec6d48079134936a65e58db31fea09041778da8a5f70ecc69792faa45348a495b81ce95870ecc1f293c506c60dbc9e393a904de0ac481783b30e461ab43589201052a42ec0f08015271e069c67f89c9945a2a944e48ac326b30f0c1d5922d26b21dca9e3cfd9278d4bee97d808aa78f4f141b893a904de0ac406a81a9205e0ecc1f2872304de1ab435a920114de34bc5e580f519594f1680e93a8a7870b941a253c18ec2062a9d4d3a912394bae1d592eaa6b70eac2ba935a9b83027c6e053bf8d66110a9dec82b0e3d4eee145839e9847308c14953b983a601a40ea4129876604a405981b8a75b022c697803903714ea65a393a906de4eb29dbc2a51e254ed65e9824b17cd4ece9d68b46a7631b7c18753af80c6059a9d6c2c515a14eae1c98292a7534e1c1d983df17014e9e0448264a32f15fc8cb53a380c24e8c04553a58c361bc293dc3ab1fe61dbc93d53a3800e035a9d0d0f300c6022a9cfcefb1dfa1a5c77c539d8b82190217ac2f5073d459e0309166a7373d0c6e182431e4137063a18bea8407080c1ab8dc0a733018c0b652578756495a9cbc0370525471603291c4a72b0adc158862527270194111538fa1621a14343938f20a14e461e48fd8a71f1c4c97c538d801e02f29c5c06521a5473e03291cea71300e4189538787aa24729c2c4e10e354e0e1d992f501720c04149538187a23fd2858c66b21614dfe0598292a0031494800537d81724daa90ac57f24294dee2b884650e394de610f904d043a01bc28d5377879a09bc1d981f106ca083c14a902f0d56099a9bac3bb06a60f62975cff31fd2042497552738afa49ca9b9c3a50e354dc63938ccca6df05440cc536d824e0c4a9b5c1f1052d2e861b38c7a970f19b414b4a19970e28642568ba0a247448c1be5369841e30ea9b3c3a306f94d962a28516a6c701840348196a6c30efc916535f8a8a1554249535d83ce4bf29adc71d20462faa9acc8210ece15d45f5871d013e193c900525790421d9c1d9857519a62fac38e839324ad460638a8273073d05360a69180a5eb02e497a47198c9e1c629abc3c503954d56410871ca6a706ac1738ff4a62f15d41d59351036147be06a93168f2b14ec3ca91eea38703241e291c2a6a3408c7f451d3897e474a9a7c1f921814d3620392d0a69707540489262a69312fc84252f3a5e61dca9a3c6df062141068208660a68b045c0948020a6871b7c18951118c7e44429a0c57d2461482631f9208a67f101c247533d8626336c27950d9876a43628f7c5710cbe47ba99cd2d303a54bfe04592fea66b04e40c4531d87260e141cc8276a6370e4c1c2830ea62f034c010531583ee0224136530d82260082802c1d3200a05b2985cec91e161c2c781530985d21b4297ec2e700414be61d98ff5202a0ba42ec519d8afa101c8ce84ec993f019464f52f58b020702979c76722c54bae3698314a5d3045c01052e785664adc15b52dd9f9e4a440df4277a02a09dc1cf4e458082391295bc06b04454a4601f80bea51306fc7e7803f0de943560f88268a113422486a9008a4d30ba41cf521f87e60fd42205125a24a0c5259bc39f202a09cc2ec4a6f8766487a525ca6f166e032c5254a6f81920334537526383a6075492dc06901b5494e0218416a497005c0b6517b889645ec2204b9380ca087250ccb9301722862918c407091548b606585910395489e20384f2a43f0a5490dc2ef073d485609681c099ab15fc66a5209841e47c6044826aa3df02a48f6c4ad250d114e1398452a3c71e741ec51d79fd2042436984f2a387163c0e5514f877e072a5dac3b701720a620e2c13503892eae1e7839e943707c461b830c923b2e041d28921123a453c3278bab176a286c3cc91c305b60b2416a80e115a22d1c589863f0cca19ac8888213134a0ee41af83d89437193c5c083a51435470e1a883d905b60eec8e18ad097570b7c5c04a1b9042493c38e8bab0aea286a8a7d14f1701286e50d8cf7876a33da8e1c36516c546e609f858f039146b61d981f1186e0c528cec5550915465e1d9812d017207028b4c6572521458e2ba92aea29f0b6c16482d515a22d1c58981f1227309bc7ea512799b607fc01d844a9ff33fe42ba9023255d44961c9829aa22f0ed47e75111811242fe0f8826ca1630ecc0fd907d84de0a52828c6850d0e1762818c60d266940a62c492b69fdb014497c4f8d8ac64a227bec03523dd393e305920e98c3161c630422580e608926b2c0530841356e2c7922c9aa70ecc9344d49806a47b26a1c03323e134f608191ac9a4f015c8cb40ab874e02aa5f5c3ab17d5348e01a921a9923188464847c980be1f22682c033233933ee311922684fb018c13e4cf78afe492a679c235229d1f8e02e87e299df0f2c84f4ce989421a6c30782a70c861a0a672cf8d0df21c0437f8f7c816b069c05a4ce3876206f25eac5ff17a9337e1fa933899b701248f141d984c2076266bc3cb258502ae2b980aa99ab3f3c0df809120b5334e1d585750ece20840d892631fd1333e2b6810d075606c2653c20f1c690df62b9837c993f018415a42138426176438982e91fe9084e1098687205d325e2c385690b41142e28581c8811b0e341c0829480570ed40de4003811a00ac0014c8d8b1e04dc0e44c758b2a1c842d94c618a424002228c3cd08a1) (ReplayFast.packedGroup 6 0x43468688514a9670dcc09385a6a963029c4d554af8b161d140e3489985aa0b2444c54ad946a02ac4d6519f85ce467a8ffc2e723fd522607480ed1b5d42f636d90bca61b049c097808a966f0ecc59b52b1807e4c32929c5fb24a50ae61d982b89b230d441ec4a23a9120d741aa8a2281cf03a40728d9081c74ac407380e31bd5266e299899a81c7038c6d740e781ce03ac6c854ab8ee20722958ce211ba603c46ca521b8b164ac40e449af815202944d7499b8a4e14b44cd42fb85f6486aa54cae5257e27baa53c197060206724a9c95306aa2552a52d4a31bd603bc6d754a381e603d46c854a185ce044c083549f82a2145aa4ec06900d64f0a50fc2d5143d526e1608b24a90b5214a4d52fda02a4bf41cf4eb3854e0a8c759549ba9360b141608a80a9372b5c1688a8e8b9317242de86dea76307840f393b0929314cc2968948a933526416482db1441526652282c514494ec62eb85c52761525e5fa83a52019525616a82c91465524e2c583bf2923168c3b881caa91f28941688a34a91b08d43e453e38a664f8aa45c3c525e15226512835914a14f8e2968986a567162c1df92b2a68f4f8c9a354878f7a14daa42c2d505920b6c53f548385920b544b154818b0e141a925c00f2495517e1e383e4a65f0eac3b3882117d64cbc04f945ea8ff356c2958da9826e36a23a5c0290e951df603d877d03d551c6a3194710bb151f6034816881af035c9ed537f83e64dfaa3dc0b3023a06e29f6c06127da0362a3cc26f25cd4fbe00393eea8ef001c00280d8a8eb509c9cc54738076022a06bc0170022035aa38cc150036035a7d6d1ed1f5a129299cc59726714bd61db92f4a44f1b4c913546f874a1c72a36c0430de9424e3139092a8d70ec48df4bb58cda2ed2883c5c9220d51a68129176a247448c91652d58032004c96a4c3b841e0db461d54678afa101c24954658bfa19baa31c0190026035aa30c0170022036aa2fc64f052d4cd62959334a85b0eaca16545da0421e62a2dc20f28b30f348174de79bce03cc75e5457a5861bcaa2ace4301d23732a29ce2d01d236f2a28c5cd0ba61a22a27c017001202f2a26c0170179099e0f081e304cd129622784ad0949512e01b80bca0370f2c80d54498796511e1d783e4a88b04dc0c45443897e18fc36354418196356aa1fc57323d950f61e3836907c150ee30e85d8a7970f3c9e55437a86e1142a1cc64f0d7d50de1c98ca68cf319e43b45435842e0ac219dc33b056150ce25f84070c9e123a99fc4bf267d50c63cc942f87760f62810c3ab0aea1d9c4109020a85b385c8119168a3730f0c8dc502197d6408438e542ba1820a4aa14c3c907c1509e004801101154ef62ba83ab277a2faaa12c4350a2d508e00c800b017950861fc83f309d9507e020803f061950763738bb0a6d30dcc9b4541ba17601b40308444a83300140984c33856e30cc1595417801e001405f54158036003405d5413882a04bc82b54098afa124c2aa84f4970300f424749c9a7fe00ec186491d923a2e041b789c928114f162f986df0b9219025c0c9c9278a2c4c16a8b80a78b4f14859c3ad216550462a492dca81f08e46e1540d884a1122a05c2b3056a09d47f0540995a20b445895407899a50162039056a80701bc15a540183ca078c15952d581b24b529ffc30d27c607fa9fec5fd0ce1428638a90a0a7f70aac71a53f9899a15f420384eca7934f2415a415f82be056401053f7a7e601bc158536985ca4da29fac3c3245949a63899268a7e70adc15893f18c4a088a838c57d20e14fbe00280daa7db001c04553eb9a5e00dc00780baa7d31b5439753e78d9640b436f52e98eea19e63b08188816b0ed40d38581016a19e49749116a7cb207c92753e3861a18041884bab85ca2eaa50cc58f0a4a28629f0c3a9249d4f7e133826d00ca419a9eec03902614f6e0348166a7b3018404553c5968e0b049e253d79fe23fa29eac4611a454f4e1e581d4a7a315f424553cf821a49ea9e6c36103154f2e2cb816303ad4f2631486f0a6a34d448b153c593922c4a9e0c3cb20314ef63b793bca777150c27753b38aae152427753a989aa145a805d00b07b1431e01f90c6a73b1b9c264850b8b1e142a9c3c56f270d4e36697803727194e5e31a86c0a71f15bc1d19387821a06c29c1c06100ca0ac20a9c15324fd4cae1d982ef27754bee08690f4a5330ecc0fc937ea453172c2e88688a1130ecc0fc93969fe70f2c1f14a4b8c364e7437849c9a70e272452583c9170138762a780ad01392f360328bcc9c2f0eac1be4da9a7821dd2525d38714962e02561c3ab1fe5292e525836f2765292e94c89c9078e36a41e5838d07160ecc13d93b3044e07c46a98295061a19b42fc8bd507ce1adc13680651586419c2e48a4b0dbe385c70e84d91a9136a64e4838d07664a649d981f1052a099c35b83e6958701848444a198992142a4e4d387170227249e28ac303c64ea413783b3025228642e58625279230ac1498301037128669e293a904de27249c181a7035e0d8c1b78ac303c64adc11192e7002a01949c784c5210e28646d780e91c4127269e2836f06e22b0c9d4826f1392086c30f92fb15a2269403c8bc91b5127261d993a924524f141f2836306de2b0c0f1826f04464b9c00a806513921c8c9c786b126562f229e4c11726a64f1e2a49116a4534ea456193c506de)) (q (ReplayFast.packedGroup 6 0x18346798c910e2615442ab8c7918323214030913d192a320c640851700be1bdc8818621191d320e38a855b073a15442a481e107ea189c84985e50bfa180463e8c8b19260ff421a8c82a27b32142a885570dc20c7489e8519040e320415291a7191d324602d920721f608248818d1b1a3e0a7caa647fb84a60e5c1c8825d03ee0d14aaa87ad07361c4c2a88c772a96324467a805d0fc6108c68584f90dee18841599147184a074c06e41f784a61fec30381f719211fee11395550d1e1c4c3fd954f19e6082c18c86152342189c28986f6a3431eb4113868f2206082c18c8209053e1bcc38a84f90846556230ac2272aaa1a3c88187ad04ba185468f8d1b2aba344488a8d148c2b089caaa868f220618546228d872aba353c04487ad215a13e411391a0aa9f094c64e554b84a6097467682270d162004822954f2a9507de1fa87150e2607840fb85d8aa9f0fd438a855b073a15442a481e10c4e424c2f28cfd086a17f43008cf119f2340c1fe8d088ff71fec215954eaab355346a5554f84a655623fdc25304ba1fecaa7954b00be1c046a755599952017c64e554f9a22017c67647fb84a60974aac954f0ff555761c8825d07ea098438a8713071215442a481e10c461a242ec84350bfa1b1c1ef85af0e4d553eaa7955baaae347aaa7c31d2a9d556612982272aaa1a3caac8207193955661298715053e556468582a51b0e188c349555984ba555e38086ff1a2955561308253044e09743ff868b196d554e2de86eeaa9b188434945e58e2a1c4c0f083f30c0617621fec5e509ba11841fe548d853e1a4a345c7150ab60e742a8854903c21a2c1fa87fd0c06424caa447fd8e2a1ff46768d0f0c1a455c89a8d1b0d2a42ba3fec3f50e2a156c389839d0aa215240f087fd21261764311948d2a7f1c0469c548da2ae1c046c352399afe455c69947fd8bfa18043fe860d0e0e34223fec7fd22ff1c1c6c0468b8e2a54fcaa68c910d160a7c91c948d19e2552c89a862122fd5236aa08713291a1e1c3d990ad09f2554c380916b1a71554e89a870b0e021a548548d6ea473324438a8d111a1e178489a8e4f0d2a1a948128d131a42346439184bd0cdd1a2e648868b1a1e48e489a4c918c16183467a468b8e2a1ff4aa886210d161a5489a8d33192234eaaa8c7012a9f1c2c6b7554d8e2a1c4c0f083f30c0617643109548aa971c046855549aa8a551e38586ff1a3d551668a87011add54fea9f95439a2255063858d40aa7f54fc68d870b1ad554fe8ab953d1a1e1c2c696553daa7a4754aa0870b2a7d550621d8d12aa7f10ec6aa553d99da1c2c67e4c55854a31528a3c7ad0d1e33cc683914719e954ee67e8cf3187154e62f085df1a6d54de25e9224aa6b08d402f8788aa670a0c0f5553180ae08d415187889bef0a0c6fb552f896a195c624552d876206e23c4c60d0f110cee1c9833a8cf3043433c9386aa5719b436155298752196462455278b16159ca485525875e4082a91c0cb0962524aa17c355285d545e0868ac30f8a545aa90c5950796074aa8fc0290bce100a202c5ef080954761298d2e8efb0a0c11f877c872b0e541c78344a7374e6c11b822b1b7d1e0e02f82a522060b863c182e0aa370c64347911ca15b185c856551984c2313a3f8c46b005e1fc20f7c03503dd545e2908c96aa2b15dc27655138aaa151c27655119612197c5c654198b264992847c57d09d91016847840480230044a0c550f8a6614da99cc3cb2671543609a83c32435542e2bd81c0aa1315dc7f15125876607c489252d78aea167481f8fe88c8f4b5c33787150c8d4976172836724b9205e40b937286f714b436c85710992161c94587e90fd61f2c41084e50e361c5c1bd845d0f25541e1d791caaa0b11d429b55038b0e149c2d052a78afe4a9a904c36d24110ca60298328a13b08d484e530f8be64c3a67dc07119f554061cc80e10c9e0e1c14c408f80be023a8d0c0692341488601a922098575004615414387d6050a624c56718914f1e0d38301278e0beaa7ac3a329e953fe9e78a76a9fb0ef41dd8b1ca9f714cc49f54f987521c6aa7bc58b14614d561d29354a9eb402c0d951ff822647faa79c6d910b553c62c5858714f517fe2ff8416a9170324a455023a04614eaa77c3bf191953b63b38beb013e0ecc14c839319a53f6e6698beb07263f6a845c3bf21154d5e0649356a9d71fac2d154e9801e001405d54aba956168aa73c62b0bb1374e2c587650ece3f743f58d95839603b42d140e781ce36540778dd2a4a7122492954e5a0d21452a44d4891b2a03d4710427984f21932a71c2c115f1538616494df85aa2b8aa6ec38b07020c3aa6dc017001202faa6cccab179303d45e454d788d637aa080c1010261523e0f0948ea69f0ecc14a934f0531535604b839ea5cf0e4c17292e6a76b0024173811b27fd48561da9214a33f13448cf50bd85d242f25d5c1a9175522169da8249049a345a441c8850592220aa69c3f90baa172c3788514a9a34d147e754cf874606caa47c1e50529287ea4782db143d53362fe8676a997193c07051ff89aa47faa64c1572785531e60480ef17c544062fc91010ced53162f985f7061d530e50080a716d95306509852f127552fe1e383c9209929d6293852d14e952f6293852d175152ee9e78b8ea9730ed49ae8311061e07849a254b78b02122aa5ac3a525c9) (q (ReplayFast.packedGroup 6 0x345c11387150e261b7c0f8830b09b2318c0c0807b0e924114a8f83ff1ae6116c33b4329844209541288d170bca18a431b8d78831308840c485e50c52554411081890bca18a4128955a8313182c1108251044e062468781f503e20ca463c9134865300a44009045211a116c07780e918021bd461441898312089c26d83291ada014c11387130c020c2c3b192230e92411436f84d921f51d8e194914689b7136c0c38d2c89b7062469b860b00a6089c3b184db26051d8e3da874d00f600941858c5689b713e411084db18fa54fc37bc7130c520d0c37b44db89f21c4c3f191551a710626110825103121c1c6874189844e08841288c7700a600a419490fb211a341426d8c8f0ffe200c1a692230c16014c3d684212606163427c8c950e0e2ee468f8c4d0fc61d8c0c44c958e264552647c60b226a1c1c63cc6951a4131de30587130f421eb498186f90e0e13e48aa8d1e8bbf33f41fa87150ab60e742a8854903c21bfc68590930c021c146844221993a07dc11085df18ee0c0c316cbef0e0a2f8a2efc221060631dc63c868f0ffe089c2ef903101de183438a95390c661a5464786f9181e18b46c04c8f98ee31e434787ff044e323c30686330d2a0884818878701de1ecc85684f9192a435e1b286f2992b1c547878c110c5b0a3c9fe45df98ee31e43c3868f0ffe323c3d990ad09f203bc81885e5083231dc110825f044e0d940f88c950de6177c37c862d1c9e3c3c8988d60991f31e434787ff0f0e0d343c2904518ee1834110822721ae443c181860307e61c542ad839d0aa215240f08c8f0bbe35346b690930dfe362a86bd0d7221f0c0ca9c80510c1a44240148403244644d48ab90310a621a546b58d41260a35a2884cd370e0a34b287dc5e12255435e181842d21ab35343828d40991f483c38a855b073a15442a48d3f1abe424c84c4c7984420c0c6618c7718f2014486a8801208a54e411391030c1a082c18c86f9191e1b6489550d5aa72089c3068633059a2f72647c7131a72407c69a4c7980a2089c8818c8f18f203d46ae50758e8e1eb488990ac98f3323c63b85e504421884077907518f240c437c8c958c061c5418181f11b02303c244867698f331dc11382210c1a01441058c8f0bca188464a90750ffe1eb463c50b5a696529283ac0f51ac132562f286210c4632466a786f906063532647c22700a2440c63b8cf30bca2f7414f860d19221ffc0778c8f0c46188464a8c311a9e301487d809124b6320264ac5e5044e31dc3068cf300a2440c64887ff10060d340778c8f0c421eb41058319044207dc64a8cf31ade531c61c90fb0122485c6424c95a15a13e430691cd092a207464a8c6b188a01a483a4c8f8f5a310c606842d012235ac6a59137239a01a46474c91844e014488185e50c0631dc110825f03ee1c548188c910c4235fc23f90d50ced32462f290b50c46324285ac5e5085a18b2818c6a5206132462f28bdd053e18b406f86950d6a1abc8188d8298f31b9c8564c778442097c65b468b9a0201446ba91030f0e1ecc308842d1ace35148e6868b1911316e680871507360e441588c3d0d2643143118d448d1734041cd8391056635d462d8c3d00d203bc86b8c0a84bb1c4c37786f109f20c643454221844207dc13542218c7207842fb943b04ba324411087150e2617942ec8c771a4a00a463c4c8b8d7a354263cc2270e2631e437786f102ae35040c3884698f333d46a790b50f0e0d347f68d4098ef31dc63c839707220d1c645863f1906343263cc39b0722342c31f9229056644246c34c77844e1c4c1c483910dde1bc427c83190d1618fc3e48d0c8d17443c856425d8d1632440fb81e117ce17dc12e8bd107360e441cb861b0c320d1c5f982b318ee2fb212ec7150e2617645e8871518f218fc12e554d8d7a2fdaa1dc7150e260fd4a1d554b8e2a156c1ce85510a9234e469283f5212545468a8912aa74b1c2c3838d6ca40f1c4c36f51a1830e451e0c08c5ea27b1c1c5f7511d8e022fca690cc831a4132460fb826b03c217dc31c8ced0e2a0e6c38983910bb232441598d1b22130a9445f4c91a4521ac46904c7987360e4433d82a5056622fa345c1f70c5e09aa31bc7031acd147e38a90ae84bb1a245f64221872e0e441a281f70aa2155c13586150d1618dc30c861d0a3e08846418d8e84430e441cb834504ba08841cd8391056633d46a58c77863a3242110c39b07220acc63c8c77063e088263cc31d18f2323c648c2a5163931e618e822084bb0e6c1c882b3072e0d146768c791a22346c192850504b91a2e0f0839707220d140fb826b0bee185438a87130bb209ac1fa839707220d14113863f0d16320c6868d8f19170c744654c8387121fee1c887c987be1c92345cced18f234443f28d1e8c2b1c4c9d2425d854a2c62103cd610e02344a0fbc26103ee09741038d4484bb07dc13082272aaa1a3c12e8d1704a634043458c890f5a017c30b87c9223a42b48818d27053e0c6430a84f9221235d2103c26104a609740fb843107ea089caaa868f1a2e340438a839b0ab60e742a883910a920784aae82b31aea10d430882a5040e1fec18e90931af11fee6ba8d311ace15242ab85fd0c0235cc6bb84ed09ba1a6c3608b3c8d171c5402d92070636440c3038205291a35d20fbd5550d1e097412982270e2a0e441cb868b100241140fb83450ff6) (ReplayFast.packedGroup 6 0x2fe469a849717f234d4307820d0c261e9469885f71a52320c0c487150e260784445868308ca204460187b301223f142108cf10096014c02e861f256e2f5c63e9473029e03625fcc6130c9e06243d28d310bee078438987150c32176400681ff1e9e33c460a8759041a320c1cd854904662f5ca398fef269d1a0e3d28d310bee083464181890e2a1c4c0f0888b0d06181c30c861f1a6a33c4321912e8d071c5438985d9182a24143298d3b0d6234d43078683053e0a949768cf091172e2447386350bb1184e3d28d31041a34a461684990c26222c3d8461380b21c4c210841f0c0e184c27c86ef1a71222e38a880d19d234d430c86890d6234ea3d2c7590312092c12682351a1e2f5c6788065225a1e923acc7591949201602c849922dd1e9662b8d388eb30834641818918022fe43d285f718021d64084820d190606240f088052766481a402c1090e2a1c4c2a4855709ea357c2718d0b1116195c2ec863515911e966008759006604241068c83031215242ab87a50c0213d4402860b18b6357c2718ab90cae462262dd1b520663482402cd571aee11842718ab88f4b30041068c8303121e945fc8d568f4b1e94600820d1906062440284610d462aea402c60b18021d6410687130d4a34623d2cc010bce1d64019820d0e261a543d2860b0c66462440084d909c641148da8c688f4b1a5460085e70c9e1d64019820d190610640c4871507361c4c1c48d5708c2221c20084450f421e9401d880503fe09ec89d8d75214a0a6462d920b1a0130063ac820d19061c543898c631ab217f433786951802355c3058d19a31213642718c698dbe357a631cbef041a1064631862f0881318e3ac81092766083464184190312318c68c84e31116110463481890e2a1c4c0f08c4f0bfa302c2ec86350cdd318e0c484631572138c6c08c63236e35da690c60b0d4644d268cc1891b02313c6074bf988c22af23acc7590616155c2a484ed17f1324e38a8c010cdd2fe65fc8c930eb1342e36c8ab899270c04106830b1abe344c3848d54982700bc9774c018d6e358a5fcc1890eb20c2c1068c830e2a2fe42308463180217dc6348c4f0cde1adc6094c698bee062438a871303c2360463485d90c3e186468191d51afd31a644584dd1ad13006231846106160c0460081890616313c68c917f1ae530066008c0f0e0e302a631cd85092e2ada5fcc189041a320c55e4759841a31743ac8c8303122af23acc18908c2118c6328c4f17f109763828d20841b097420c820d088d17ae1268be8841b2fbc106825d18d234c46bb85eb0e12345a2f5c5eb0602318c6a187a70eb2324c8a58c88992700ec0c491e098d3083401d81890c1654e46858d3718d2473464991e11a1634841064c698f5e41146a18c69060234863858d1c9a171c141064c8f89f6342a106c20d190a323c3838d14991f097465b43ff80a600940c0807a841b0ffc12e84190a92155c6b38d2d1ade182c18184ed1ada323c106830118bd083620c87130aae154479d8cfd00be341427187a10d1e1eb47e290ad09f242a43798d6b0632083433e8bac991f1a546968d67088e0c0c8b98d6d19fa0c0462f84e3046a46221ffc25d191e0ffc6b34c8f84ba555c6b34c859ada2fbe3008d209107130c56843ff86060ffa40ec6f91a4235b23f1c4bd0e450ffe37c8d6c84bb2fbc2fb81890a92155c12e8d2109da0ffc6968d6d0fc6317c18086fd1a291f8e2718d050f421eb43f18c8511062b2a1ffc25d0df62fbc12e86e10bee3484381881d0f5e411469b8d1d07fe0c0426f8c6887ff00a4a8f83ff226e116c64748838466092467e907f1a2909765f785f7083206242a4855703c23484276825d1106363c7878c4f01de30426c7c71507361c4c2a883910aae186c79d85d90c821ae43598d691b020acc898425d88321c4c2a885571a72186c79d825d19e1220e2ab85490bee34842768bef0832062438a839b0e260e242a8839103c2363c30d86f10dde3cec2ec864125b21acc35e833905660f8444191311a120976119825c910733f41198882a263137444582c51171363e32785570a9217dc69084ed17de06246b78d8b09ba363c30c91470d3644c26c7c6410d7a363a8a3c6350c3e2b241198d0aa27b4fa43d051379b0235a437d8f0ea26334d46b58d7f1b0e00a42f3881d0f5e411428e8d43225736141858c66a23b31941858d80a22734ec6b891211b19443e1198d0c97df10fc2fb81892a9a443c5f786410c362f8c37d8bf2a21f17dc690c71306164ecc36f4c8f8e2a1ae43374c838312156c2a4848d189e122a63cc2a7167131de1528a9898af1c0437c8d0f060634da626c6f91b09198632186970cc130a637c8bee844307842fb943a831308840c48ca884430884128825503c218dc3008bc38f6a32da5dcd0452242359a3dad3a50ec734743828d148c6f1c5438983f529cd07de38a93fd0cde0a3c22d8bbb005e42320c4c18903ee18dc5eb822104aa2f9c305825117a6089c38987630e0e2fbc5fb86df0616320c26c8bc30d2a46223b1c22104aa07dc0c48be704a22f4c300913c8c6f088412a81f703122f9c1288bd30bca18a488e43298d6a35f20c4c22104aa09440c48d170652180426dcd770e12359a194c22104aa09440c48d1700a6106438985510aae0ca469884db1aee1bf479d8d7889b700a4110825504a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa646018465050a2bf20a2c04b03c207f401d818903fe09ec2a883f503c2152438a855b073a424c2ee802308c2198440387a92232304437f881c81f3008c34c864f1a621184698867b0046129c64185490aae1b046b380f90c0235dc27684dd171903e601184a7190619ec0c4839103c218dc8938d01205e0a9459740238096081c106802301f207dc6a240f9844210fc5ed4023841a081c011804b031203e46928d4507d6179c2fb814506020c0c62c8d4d1a0a1e840ed8d510d7a19020edc6070c32186c30f8d4b1a9e33d432186c903b61cba0a2c04b1a2235040a2861b0e06353a0a2c04b1a2217dc01181890e2a1c4c0f085d90492322c447869b0d12352a07cc221041a0ca46ba8d310052081c01185e707ea06241cd839103c21fc460580410802119c909862b228601cc31b82b71856414c18c8601217603e427c815d1aee070c6448d67009e05143ad912088cf345c6ba8d010c220a9441681871acd1006106840104420ca46ba8d310606119c6bb8d0100a2440c5dc87848803088403b88850466119c6804329841a088410387150c460ca4344420d840e012c200820d1a4a34d428f86b51a7508362008207041a132a2efc06318e1132e02584cb2a861c542ef44cb8e2a132c2efc43517da188c34486b517ed132e181804b21a9083610680770c5e111a106c401040e008c2ee820d0606132c6c287051ad5132e38a86230d261a2414f869508ce09342ef80510f1108361fa8401040e1c5438981e1041a181c2ec860104ba34543838c84841b18bc03b88850046177410690451002454a106c62f00ee22141fa80230bba1c5438981e10d4a18cc401834d041a35ac31185d90d12180435a9112841b00a4890917909963fb466181e10c020c2c10644cb9a1e345468e91790616314a200c207005e10d4103802f0c12008c34b85dd03c210045eb824d0c661ffc34784cb19e218dc28ec6012211132e1528bdc88cf06242a885570c56450c0399043066e1464829440188020c0c661870519651006200862f110a455c3ff880910024114103802f0c12008c34b81892a3e119a200c62f110a455c3ff8809040e00bc30480230d2e062420084678d02117614f82a524262f42200d1570ffe2024400904507d6081c017860900461a5c32185dd00960624014908d08ba119c074889115a61a0433f872f11060a7c15285890946132c9098bb7246d083631b8c50805f012c65440238096008c6928d47041a35142008bdb005e092c11a8d1119ea45cc648402f8312313c602802f041a351428e8d4b22ae2004822908d08b61a0c35d8d508a3b1abc34184bd0e463542200c189189e03bc602420d8312313c602843f01de2f6a011c1890442008c6b98c4f181603bc0fbc43517cd008e1fa87150e26078401186230bb21a242fe86b51b05008e0f0802303ee18dc2fe84350bd507de11a824d086a2f42011c40103ee1c540118d7f27fa12fc2104023a2ae2004822820d03124a5421080231935100602581e11a6617f40fecc572a9507de1fa87150ab60e742a8854903c207dc91c91570bfa18dc84987fd1b0e0c0c62641f7900241140c481f71afe313c606802f1ad645e428e912a83ef200482285e103fa10d410685fd0d0607dc22d8029080108366b491790e0a44720fec3f50e2a156c389839d0aa215240f081fd0c4e424c93e86011b021c146b441fd8ffe1a3c10683f503120e6c38983890aa20e442ab81e1242618ac8a180730c6e49f40fe9053053230ac0ae8518841b083435d8d03086a0a945ee8be8841b34341528bdd086a2fda103c04b1a7e08846ab820d009634fc1108d5707ea1c542ad839d0aa215240f0860121260c0c10344218e2a5332106cd5f0e0a3552025c421041a1d640258d570dc6357c126824b046a2f7c6898cf922e64262371c24b0606344a025c20d0842320c2fb8c930bee10840258759041a320c38a839b0e260e442a4855703c235645c48d5d0c1e190c41785d90c36187c6b08cf90dc6301c15982a5046608c45ef8d1310220c0c1808c351abe317427a84a125c51b8e0ed85e707da304c3d087ad0e5e1b8c856482f831200348fd8421041a35645c48d5d0c86183c02585e70eb2320c1f6839b071215242ab8299182a344c180830318ba13d46af84e31a0a20bc89e4c15831200541cd8391049208c45ef8cf910220adc9764b89884208345c486b11ac5300605e92a301152e2638a90b688431d641068c8303121c5438981e108422e242fb8619182a176400691fb18021a24006839b07121524358829901da311c7a7910f17ee34bc7f790c098031c54355866e97f31c541cd83910d12037c31282b09713083420c84408f4b30f411a8c248843062421087a51afe313c0798c0c8f4b10843d280f517d91e9602584610c9e1e94210820d19061b0434a871507361c4c1c481e10bee0764445849918860a64408c061007606242a490c11fde51ca3d2c421041a012c64186831afe11843538b9688430834641804b0832108422046838e2a5192309c0f31815108624b87150e2607842fb842112121762210c5f7092e1c5430f86350cde184c1cd839105661082309c4610d322e22210cd030d420a9459c404b841a320c38a87a51a6217dc0258d330cde1adc69d404b8f4a34c41068d290e2a012c34a8699216e34d2025c20d1a52) (ReplayFast.packedGroup 6 0x4684012824f00a635a403d85dd069a200caa486330c421a5c6b541898312000466d820703ee0c2c62f8001060634542f28607087610e42168be31ace35048d08025049e014c03d834d1006131434a86330bba35a435d8d70840f0e6c1c4848108fe0a620fbc0010a92155c0fb830109e254dc91284bf040e1c8c6b84207800207dc18085490aae13c4a9b843b0872489424084bf040e1c143918d8c840f2f9c0778c0a83ef000421c81f70ec6345a0fbc0010872136c383825d1ad9076e5f98be309f62f6a07cc187196500be0fb80010bca00bc07c8629064a00042f280f90c521884313802f03ee076c1038ced1a22475468d42078e165504a9e8d6a83fb0eac806933281f307dc017954703ee5514017c02f0a92155c18180f8805f07dc31781db0312000466d85e50c060fcc38a87130aa2155c2189225005e429431486a923a614540fe8ac9158a2b3410384970a4635020fec5510002180c0ed84310aae179401786290a2a062466d81f70c5e489438a83f30e2642948e986a9009207f41068ba7044235ac1258d1b06060c046c284e118cd088600081db08621794017862903ee07f424b8d410dfe353a106c24b040e125c6888d411a9e13fc8f08c80840f352c6c384fb1ad507f60fb80010c064894017871507e61c4c85286a90312336c31791d3174900be000922503ee18bc0c48cdb005e1aa48e98ad30312000466d81f70c5e489401791d30d52076c2188235064a33d467e8d0706060c0424b8d09040e3142017c001244a07dc017818919b607f46b48cfd0cda1aa411a8ad283fb154400081db0862155c2f286210a2a48940fb802f0312336c0fe8221041a0c2c180825c83fb1544000860303b610c42ab85e50c42145491281f7005e062466d87130dbe07f2110c5510002180c0ed84310aae145491281f7005e062466d871309c21b7c1104325846a092c676420d98b23194635820d18a108866a68d811b163424106c66d0d5213ec11a8acc83fb1c146c0866d0d522b245d38235191e33d20fbc1db000210f465b41db81ea00bc0c48be9189e03cc5dd41458b361c8a083c7472a3641d2017c4a700021794301818903c2193c07a81f7005e2f9c3518145020e2f6a0a2cbe707360e4431b862317a21b045f682b3046a31da083c1890002336c327839b07120a641f986030bca03d40fb802f17ce1a8c2ee81070122181c20c81db17a2051411a95350c420a7c5f987e524b62f1a0edc1f701ea00bc5f386a30312000432784a70bca180c1f987150e26429431486c117da2fcc24b8ac5110a0c0c614410797ce129c38a839b0e260e445df953117a218ac8528bdb0d822fb415b81db18f100be0fb81890002336c327839b07120a642f2820d005e18940838bf90d2a07f46188d4519ea1774a9841fd805e06240008cdb0c9e0e6c1c48299020e2fe434a85e50c4218940fb860703fa12646128c45187a1e9402f85dd0c661ffc34787ad222a54ea0fec0010bca00bc31086250312336c327839b07120a640fb8049020e07f48f0804a83fb0e441cd82b1072e0d3c0fe80ed184a30641928c4483fb2c5c1628aa0805f06240008cdb0c9e0e6c1c4829903ee129c1c8802f0d8207f408382b703b62ce41628ac4820f0624000804907e60e5c2ab81e1020d07f610681fd1a950836218800083fb07dc253864f0d8200bc0c4800119b60e6c1c482990a92155c2188d451a8207f4562824b1a220c0c1808d4d18b213c4103c4e1173107f60008431031201241f983970aae078424d8c31020f018404890bb011641cc0a692b1020d07de00080f50bca181c11086190c3e1a9c21e814483b7126424b8c42828b2f6c5f68bd10c86125c15291331f8903e618084f0809732846648701196d00be35186991ae9008e03490ba8003000407a80228003008c2538c8300961c541cd87130712078400085f7044234945ed81d9005e05146a3829908c2076c6a5888b102203e20edc7150e2618642ec88f30d6235420a2c04b0442008c2538c830d061adc6a8402f809600041108023094e320c34a86a70d06351a000c001005d03e624d8c308003000407c83f50046129c641871303c22fbc0a287050dfe36046c586830842189c93e414587ea1c542ad839d0aa215240f08d691ada17f437c90931add03e60008023031235cc6278612800303e40a28cb7000234d40f087130e2a0fd4311851d0bb1000600081db03c218dc3008cc283b7078400086370c02155c2a484ed004611842538c8300ce076c26e8cb283b706243158ab920a6076c382824b1a29076e0c485510aae410c996400180461184351864f07ea129c64181890e2a1c4c0f081db0c46176430080011a121c1467e4001846a183431186a30bba1c543198801208a46d4000948d0f11076e68386c1046a2aea0a2c0f907ea1c5438981e117ce2fb431185d90c0218b207cc02301f22f5c2308be70d3219ec32784a7190606241cd839108ba1b045978abb03fa0acc442806d225a0c0c6148bf281f3008c34c867b0c9e0fd42538c8303120e242a481e10076019c07c85dd0d82076c23087f103fa07dc0a28c090c021c1460741fd957619ec1cd8391056e484c59782a70f49076e2ee80670d3219ec1fa839b07120e442a481db03ee0adc61692132a6233c20fbc0912182022c01081111f9d076e327839b0712)) (q (ReplayFast.packedGroup 6 0x39d2467c2e527fd22e61fb83f30d661aaca5b447588ea0f62455c4a90b4522863b8859e913f069c2c0900291235434423488b9c2603946f1483f8a66149c41f4889800247a2249c3f707e619b4249488589564a1a441c2071cbd21d639183e490df0dbc1f3485f8dce3a2242dc3ad105911c68b48657104e1eec238485786e20f9a429c597293d213e61b8d52905f13c4432482d85ca0d8c188481d874a4dd2408c2e506c60f1c1a2480f89e2216a404c4a520921d92249c5810172124a403c0d11ca51ff647c853b11611f962c985148f931f24479865f11551f2632b865911411e960658e2c8f13083473b47858b26145a3bec3cb245d1d8e1e490968eb716543acc57b0b611cbe2f495328d430a0c613446b850e11aa341c5431f9d190e1408e0a88d711ac4504613826a04e443a4405806a1012148c58b078652aa0ddc4f10ba2170c3978643037615e42bd866f10a6217c32b8eef0956215a0ddc72f0c8613c43ad85d10b9616bc86186890b26184c14881bb0eb23c4a148c5d10b961a241fa8ee50522126c3418e1e85231a8448241bb87ea0fcc22185d10b861d8c4828857120213ec2828efd1cee1a6413e8efb03760a447e747638932125c3418e268eb70fd47758edd0b5e164c3098ef509f6246a341c01500360362321c72f0b6a13c4397864307ea0fcc22184410c7e1adc0ec8865002a00341fb83f3003652dc600876c8c871c841fa83f30c86110435b86b11de23b547868ea708c20a0c63f82db109e233c7e9889e8c870fd41f986831dba3b2c74f921f0bde1a5435b8ee3050611849ea864320811a0e3ad87590d051d6e3ac8ea10bde1c841fa8015001a0fcc00d84410c7e1adc77787f11bd61d6c2508e212176461c861857901791d6e46982db11111d6624b89088e5f12f447c84f10eb212f42e885c3098619bc3978657124d1cbe7888cbb0e5d1d662e885c3001a0fcc00d81a719461d6425e84c3017a214c3378bfd08d632e23acc1a70aa6170c2ea90e529e61b7c660472f87ee0fe42d485ab0abd18460868e5e8bd70b941d992788bcb408c055458386ce532228ec1dd03be1cd2278c583123a147400681af0036179405e85eb09e223ac30880a7098637aa28ec5d50bd6170c36f851d0a3e1b8e36c8efe8c2350b448645eb8bd624842c1c4f10aea198437185830a3a13c41f987eb0ece20843088ac317d63fa49998109013e1b4c3279409091e12fc4868ff90e5e0b7c46b46e38a3a1b8c3f5876710422fac23593328dc713c42ba86618a6e168c2c2858b0b0e16241fa83f910e2240429986e28b0713c42ba85830a3a0fcc3f586110cc223aa37cc7bb08dd147627883f31d9a14742788683123a15d41fa83f917d61d9c3f585a30b0a162c2c3858910e22404a8786e3a93e20ea2c1c5a30b0a1be228ec09f09e21a0c28e86e3014e02942c146e38d761c8a2c1c51d09e21a0c48e86e30b0615f425f872d0e5f15d439785370b4614b42c488fc8e5f0eac3f58821249e229c4869525059a22e22c1c4f10d06247437185430aea06bc1f985830df219843f546f987ea0fe429b85a324b214cc2c588ef1072527c43746e387ee0fcc24986e3021249ec56188eb0ede20ac7f486d328411b8e1f983f90dc620a43de85370a5a13bc47546e387560fcc1fc8fe9249e1b4c27a88ea8d071a0c28e83f30b5216ac6528ca320051a0e1f98ecc8c27172c2ea86ee8bcb12f42f244f189e217ac30983ab249e20a43a180f317d5184e00681af0036129c2f280bd07e623ac05386131bd113c6278891c8bcb15e42f2446588ca3b4a278c4a707e61b2427887eb0ece2084330868317d63fa4999809f0c9e123c36c88ea8d9316142c586c925b20fd4a69816310f91b262c48587120118b629384b711dd13c62ba85a109e214b4316468b8a5a244a341c3ab0ece20849bd8bea89e3129c278867f896212dc47346698cd2239c25a89048cd312a425788f28cc31d9c41091d7158518de25383f307ea11042218015001a022c31f853321c118b625888fc8c27118c230935a8c231d9c4108ac309c63fa22f5c3f307f215dc2f584ef0bfb1b4c08493168bd70fcc1fc95148bcb0fdc1f992cd091a1776327855b813e4d6a28fc4dd09be4c5a28ec3f31db513c61fb83f307f215f427693d1091a1b4c327809f2779138625f921e89b700dc407432f8bd21df2195c32f06551256027849484171a3c3d6919b0415132e2f18632892b009c0bd824300f511fe9df909088cf13349dd926488bb064c9cc44218762491a200cdb101d2388a194c3a90cb2159c38e43258d22515a110c5e7182508361068e7309fe3b9a106c4fd09f639f2103c2071cba1374732420789c2137c76b41f79df2092c75f402f8bd200ba0c4ce1b0e163892083c241196d00be141823d03d50096024800119be19a2000c02f004a355400085e50312344c1818d5f0e0a1bec08341898e061c2c083cd610c36355a012c00103ee0094181830b0bca10ec21c842d020e000421c843b040e00940fb83030bca0624381870b0e461ad46bc8be7110a18a43454207800207dc1858303004a130c2168439087617941c48391020e1f240c4410798a6345c5e98d112a8e18a467684950476041a0c4c70b1af900960c484bd031207dc1858c5f00020c0c68a85e50c0e10ec21c842d09862f8c6b38d410d06) (ReplayFast.packedGroup 6 0x31ca407c7130aa2155c79d95488ffb00fc91047f18e2a2f123e4c3a9146d1e0e30f825b27251d2e0008241046a3342345c2410452340233fc60b099519de35285e7006a0a0c96f4673973e2d1433e8bb28ce3118454f466189623f42309c3bf074615a46e981b28bd3003414c8295012241722eac00d079a09bc1728ff726a606b4a80941f00425274a1a446b87260e1418643f9a402336a1fbce711b5a05d472d41a1801a068499343f3801243c2126c24d1b6608cc758424d849a08d46d541bb8a0a3b7a006c1bb12420fdc00683f307f220bc2b392a70d1611ac81f867089e30e8ca174493879e053c1b39218801b242433b800d11c613c44328493108d174677886731db9172e7ee94ee89271ff416f82c905b60b5449388bf112a22c4a2d8493119623e440e84b72a09170e25d85368b3346bc3f5446b97ea244a1fbc00d11c50fd6121874a801b20bc00685e8803f0f1c235401b86c641e200ac3c9205d003600d93c10b96174400f85d50b8651c400a83f720ce1ff40068eb3117d003600a85cb003e0fdc833800d0d2a09ec1ea87fd07ea387c70c8e2715761e0a1fbc01b2a0e003200fc01b001a0ebc3fe85cb002a0f24817801f2396088a00fc00d00360ebc94e401b8e6206ec00d8921003e166200dc1bb124200342b387fd0b96006c465889110fa0fdc1e585971fb251e4931459987ea1f221fbc5cb0baa1bc42cc400d801a06ec490856907ee1fac3b392af11610fde0dd892107ee129c33044e18ece1faca87400d801a21921d3c3a7270d11ae1b19218801b11ac0dd89210c260ec41fb83f5002a003400d84bf0cfe02fc96e883301b2150c39884e10f93534c41f467f87960ec423583f7002a003400d84bf25ba150c93192470d7a436c97f4613837619fc30981bb1242159c1fb84a70fe21fa43f58fdd10421f2443388a7249e0de491688a28f9306ec49083f7094e184c2b387f10fd620843e447f18b4623bc2c588728f930ca41d4924f12191b2636c94f88cff1c8ca3546138cfe15fc1d8801b25b917a6309946b076217a233fc3b10cfe51ac2f4d2470bd119fe1fb81bb097e1c8a33bc533108d007e49085cb0baa1bc400f8597107e16664808f00803f0fd400f801502ce146c2cc46699e3608f412082291e7911ae235800d003619a405f92968cd3477c23545e98b9617442ea85c328e21ff41fa8f151dd221c4716448d8a4e4afa235d29309e2212c160884887ef06ec49083f30bd211aca0a86c9091e193c1fb848d0ac24214334446b88d6477c2f4446b8bd206ec49083f707e611ac246848f210a15842c0864f0d9219a6407852d0b421fac410866888d711ac49383f5002a0fcc22084430c7e34ba339c4a11c4119c636485a088d717a434a846b0ce2227c46b46718bd21a542e885c307ee0fcc2a18671091519a638e93330752212231bc5330b4118b61d891ca8bd3003400d80bf0ba2170c2f486730c5a23e41f989048c2706ec39145e9801a006c31b80c30376248431686690c2618fc0ec8ea10f9217442e186770cfe17a23e4c015001a0dc404545e98ffa0fcc7b88dfd1ee63d742f487f08cff17442e1867707e619fc11e887e8cff3eac7c88e070a5a08f41408d488cd318dc006801b0186529231bc637001a006c05f94a48c6f003400d80bf002a184c31f9297011518b60dd867f1241184e3fe85d10b8619dc36044e18b960fd400f80150baa1bc40b3851b0c26222a235c1bb124217442e183f5002a006c43a84e10cee19a42358d471ad218b43e480d919ae18da235c1bb124221d4270846a8cd317442e1867708d63562270c1bb124221d43348389072215241fb83f30916138435b83e48cd315242e885c30ce24b343344875911e06ec1c4839110e9223e447801b09c213c443283892821223e2e885c3116e19c421f81bb0e4600041c483910ffa2fdc6758d891b060f8411f869b06de223a45bc38907221af41f247c98ffa0e6c1c882b71afe30fc25082a7116d11ae006801b017e00041f987c909623a84694846b180d1f26473865f114519a62e885c30cee152433487c91ab123f61cd88fc90e3128443880c9116d1ff63fe890983762482443c001052521fe443865f10fd22e61b5901c8ffb48a43fe88b90d62487a45cc8b911f22e24254890897133bdc3fec6c9245222e45c488e30d6a1abc2b386b317721fac3fa876710421e743fe83b317760efc1de83bb10fa22fc46581a904de23f47fb4bbb91c6172c00a8bbb034e0e9438d83d90da60d4460f800103e22254915824b04623d625ddc865074606cc1ec809f06ba4dac44a4bb9894e168a5c4c3ad17112ede1d6945e971348a435a85d10b96491c3494abb858a22fa45ccabb08b648a434a85d10b960fd41fb83f3105e22e42c08bb7296e12343568f931f323ee430585e117123a846278227241a00a46e682530d263d2c14f9534976f12fc9144ba7875e406a5c6c28318fd2e262f080350482483257ec2411d412aee25889089543118c2308dee923703843528cb4920b3b34a6b8eee9203232c373891a91fb000414a48f3874e0a140d948ef8a5a14da475c00107360e2414a48d78ba2170c1f994150ce2123a41dc5271e0520e60c08e58906720e441d87951065230ea778fdf25c921ae09b8e7e8c27184c461813710d519a61fb83f3094e122c33448d3826e))) (q (q (ReplayFast.packedGroup 6 0x78413b864f266620a43a18beb013e401a13bc1e503c23f520f3c5d30b9a17140f181e50bae079c0f08861034e0edca478293017219bc41882b304ee1ab4666483190c20edca4781e503c20a4c05c864f079a0f4441883a511e920c6418886d10d220742b893550f3121de45782db03ce078443c8c3110c20e8c9978799186a0d4462682df10ee223461d88c4986b0b7c0f181e1274e2232618c1e503c230c43368fd4986307840f29423200d21e61d28878922f0dcc48b487983ca07841db82930172523c2e985c50cde07940f083b7052602e4a47864f05b621e447a8351122d23d6972879911ea208461a48799862079c4498879187606f44638c63121d30d62b8946e98630d44449887907a230c2491ceb3124530361e48c56924738641528e2691670b7c16688b291330ef445e468b879a0d3a143c28705aa22ba00ec5c5001600742eb81e102624d0a143c287186a2182143c861050e2264491868b0b26303426685190776311c0b188c6981b22642e2800b003a175c09886df19060b54606492386a20e8c1ec8c770f321b4c3b38ac30212542463948a58da6319a345c68b07aa17342eb87250de20ccc1b285cd0b8a190400581e500260064449892305aa18c44578d7d1af60ecc44f468b86a221841d185cd0016079400e85d70de20ccc19c88a50d161b4c17f8c77077a311c16a88bd1756303c457468b86a20d94143859310c231c42bb92512a124994084842f0746078c0f381e11586224c3b382d50f3222bc1ec83bd188e4b843459381117931c644c800b003a3212452c2871132002c00e8c7106ca2294642c13119063034167889298e317142eb86df114b15dc261928491330a1c2e685d711320d9c4528577099a049c27786f10aee321446548a5850e2264430836718e20d441d185c50bae1b7c648857507b21e643b381b10212320c16a88a499230a1c44c835106ce525c638c3b9258631c2647c47d01792266143891707024b0c1d98898991707940f38cbd197e0e7a641c1e703c2452260ac3651829226696a8898986b15d41d181e503ce07841d9830f061a1b4c084871b10521d0c0da82928ebf16540e9428790c21d7c143491783ce078461a475f8bae173437789170ebe078c0f381e106a20d7c1a38c8310851d7e0f281e105aa22bc3af876710422fac999809f0c9e322a3afc3a303c6079c3af879925ca0f6443c83b90d220d1c1a78843026614ac0c5807906ca224a143c5d70b9a1bbc43083a303ce078448b88c7191e15d41dd86e709e253d40fe8c770f321b4c3b38ac302120c541d988af050e3aa2647c355118d323626190c299170ecc14d4c898ada1b642918816990b10b48764c83870230d2640c56718f240fca814c7f8a4e486a614cc291bde0a141418de498fb0a047be4c798ace4dca63bd3d707b11c3629586e70e19302609f8c0898e70e8c1ec87990ece210c9c7890e91c714b44714c71877e0eec4344c6b8b1614cc634c5670b41319e084950898cb14bc4714c638776525a62fc3a92a5d30d6186812727611d2e3a583c9186931762c5935698b712fc918474b9fb2224c16888ae8d17078c0f0874b0d16338262ccf27050237fa62bc1e503ce0ebca4794cb073d308e1d7800b03ca078400c8c23291d314e2bc925e98a313ec7744877a5ca0b7c43b4c4da65e50c2623c3bf10f1311625e85ac988712f42da4c3f8ace540a61bc3c7246930d645782c1117930c60f181e504ce1aac1594c2b82fe36c2614c28505023a92612c381068912ae2559260983f020c0f98264983318748ac4c15841e41e2609c0a9014e27724cbc4bb0962265a43ac2b710ea0ac2608c2b728022242607c001073623f414986ad10f9303658589dd279e25ba605c00f000a02f2604c5232739301e99881c8980b0b9493f4c038aee101c825855509dd3006093950897fb0b941b3831097f315cc05394f497ef15b43a74bf39d8e3afc37f8ec097df0f4484f480990120df25f6c1370a52486a5f4c3d100192f7e22784ad0eaa1eec3a080f708de128c03b83fb17b710642234bd78be6411a5e9c5290b412f461d8857b06422eec7e74bc783aa4ee443f4bc5813e03da5dfc529192d2eeea9088f919dd244e87a891319192ee629084c90b3e45942734b898a620d7c33c4b379fba3f2a083c00111fa32643f88106801b165484f800d03a52aee97481c891870d7c1d288c294331d9c4108ac31ff61c6a493c3a306be402c9c34921826e2862489c7cd0ee92436042807f004124261199102920301ac91e48f9812200fc00648ef83aa0e040df48e78626336ca04483382ea20ca075cef51c5603ac6dd48e38ac61682001cac300062faa46bc3a5249e3fc440e48cb8b26460a3f1c6ad0fc500360068fe4917f003499c48b7801a5342458c00d2971229e0068b36914700349ae489f801a4bf244ac00d2689057e006815e829b00340a640b5801a02d2448c00d23dd223e00692f884ef003413b488b801a4c7243fc00d19a921f60068c2a842700341094875801a4c02439c00d24f921c6006905090cf00349694125801a0492331c00d0cc52196006905a9097003485c4849801a42922ecc00d0bb100860068020908f211c72384991f3d211e24b849b1c7520fe02291ea8f471e8c9194833804e013c03d482f8002326237bc00109f213ec27e8ce70dee) (ReplayFast.packedGroup 6 0x3c0473e805d01e103ae71580eb028610dc77341439cfa01540168ed9198e199c75485ef0c3e4e4c18c807b1cce106478080f1841a050a075ccc70cce3aa403d8e6720fe3b1c0168ed91e0208f48fa407b81d601ec6dd84371e02177c106407b88be03ac30f802d1db2331c21f8dbb005210cc7808ee7041a014c83f806f1d8e20fc12481871d5248ec03d8f170e9217cc3c082ad0c8103ae07583011d5203c4130843f1b7509860168ed9006a41fc73e804f04c21eac3a68f0102fa08fc03d42ad805a3b6435c8f0f047e1a82130c2610d7a3c62130c02d1db24c3c78091211e2d03c6075845f1b76019401c8195011503ae0758dbb0c2e03ac6dd80531d8e00b476c8cc7049203c40358f4f107e3c4c754860f084603bc3d78df1208a1e043fe40f19c5603ac0748dba81d7177c03292ed0c3e4e4c1e68cc70cce3aa401c8ec703c600b476c834905d6008421f8ef501da38ac0488df1047a4c92016c02d0cee3c22047c2610c4900b61568ea901d636ec21d8ef51e0203c4773860b005a023c3ff87ad239a201473e8e2b00be3ad40f188f918c637c2047c2ad1d5203ac0478dba855b00b4244830b1e2d03c607584311b7503ae016867f1e1203ac75482ad1cfa07840748e2b11f237c421c80f11de90ab6016867f1e123c040758ea906023b1c0c38077026606742348ee70a36083439c8eb504aa09244ad420b8e123c5a075c67f1e12082c11f867f1e123c040298419004e017c75a80eb1cfa08340be807b0e921d1c3c087ad239a107c3078f13055a38ac24c868c855b0ab4894872f1e1d03ae02f8eb5005a19fc784807708723bd407581e311f2364a33fc02d0cfe2f542448f168cff117c24080ef1be1189602f8ea8899739f447c8e2a89131c14780428d80be3ad20e6c0db039a53520f4c7051e2d016678c828d1e2d00b633b8f09005a00c67548f010e0a1c2c78b83031d8d00b602c8e2b0cee3c24733803104821dec0f48f0f099620043c0802d0f3e37c413d804309121bd2265cdbb00be3ad4784824109963b9c33f80ef0d3e37c478980911201132e02f8eb51e120904312862b055a191434941e99b76017c75a8f09048200c40f486a50e5e1dfc3c0834d1002132c41986091cfa3c4c7a7930723a11dee784877b0f022004047c2410bc610ec77a8e4f011d1dee120802d0f3e1cbc6f8827b1e1e122487b40598cee3c2402c8ea90bc609040748dbb086210ec7738ef5100a441472746259e26182434f84ca80b3180c02486771e12331c0748dbb0ef6094c032802511123b9c31280591e2612848b780e50f6237c44068c4f19d23c3a3bdc0e91b7619dc7848eb519e61e1c3d984311dce201421d8ef48cef19dc346c4391de919de21e8c46811f10c4773405f811e36ec02f8ee70cee10c476c46778d1a19dc77a468d8d1a38ac0478dbb00be3b9c1148437264a3c246f8860d0d52476a346c08f1b76017c77386771dea427421b8f088cef023c6dd805f086a3b9a047c08f1e12017c30bcee70866117a047c6171db217bc028805f1dce183433b808f102603d4787829f1e261a3477a461780be3b9c234c42d08bf03d477a420b885e3b9a047c2290c1a2f743478c7280bf023c02f8dbb18ce07ae21f8ef480bf03d477a8027011e08a421c8ed90bde017c3bd87a10e5e07ac6918f0f04f6116c62d405f8c2e017c347910304123c4c14f9328811f3c241058dbb01ea03bc0478ef484173c242f192db0c2e08a46628c671dea082c0168c230ef61dfc34787ad0f5233cc7e290ad0876163476c9323178211a422f84ab099248da105cf09011f37c42f1861700be08a46628c711b76009c639868f0fce2f74715829f0122036c0348e7d0416023c03d4c73804e178c3bd87ff03d60b643194c718bc608a4638877b0876476476c4c718d1e482c6798e2a98cf185c11490c51c56319c78485e31c9e318c3ff920b1be1319e11490c51c5631c46f8803724161dec3d0922118cd31c6114932518cf10f476c4c638d52308a62dc6b90ce9315e0c1817d1cce23e473e4c4781ea36ea61dc4bd27a130d61b586f2986300a48a84005801200140b64c2384824c82610c3a30f2e1e647ee87671f9605e40d84c0d8afa316a604c3c3181120fe000883e976b06a49c0433b87160cea484c0652a3921b631e886c91eb00048f548c580a224222efc0390bbd22f61d7942880370f1c00d48bb8aee49420f7c5ef03dd21a61c688688ccf00048fe44538cce114a45bc00119a122d60008cd89167000466e48af8002339a44cc0011841023e114808e911b4ee48024213a162084a445c3b5116d22061c592e690f30d6c99a487780024caa436c37326290bee00082fa90d30e6c44545d385da1b4223ac4b109762b1213bc4d109dd099e1378bb483cf11d42d041e5915e079c13383af291e07940f0829310d202e42e985c50cde22f40f182770796518c43686ad124521b675b82a31c5921a61d7948f0c9e07940f08293013e4d6c4304267915e07940f08fd503ce22bc46f864f10d219b41648267116921a616488b3117520c6053935a84cf226416483a50ae20b6c38e8881105618fc3ce8d9104cd17361a891e284ef193c070901503c6327466682a50d5a322a0f3c1e711be22bc0f1801528a2303447581e3002a308c356842083cf22bc43b81e706be210a0f3c1e703ca)) (q (ReplayFast.packedGroup 6 0x17661f583f107de1b6492487dc8baf165c93245d5875a42aa2e2c5c5019a032453845c59672032c52645b98bde30c22d6c28905f515ae12581d689973e246e782371eb1127e137838305d60a54809849d8082008224ac9932976281a244c0cb038e1dc492c448387de0fc43a741e987563122057c4070afa048495381e91e5a13442678221015e0cbc31a844a81ff15f498b8fe9021220a46e08f2c803b007407f4131807e513409844698b2a057c0e941eb806a07aa232c58b14ed117e29b85a30b16107e2968a7687ff13fc27d8e8287eb09d404e434d862607640cf4349876e06fa15dc38b057508167418e8909f63a1a02bc2a300ae0812005c00b11f10cbe005890c859f002c5f4400d80160032156c00b17750aae0058bc6851b002c5e8428780161752130c00b0bd1096e00588be84b3002c4454255801622520afc00b02bd0536005814c816b002c05a424b80162242124c00b10fd084e00582128483002c439423f801621c2112c00b10cd049600581248443002c331420b80162192104c00b0bb10086005802083d72f042f791f283d330342aa940483cb150c0e941e1847e370a0a4c2331b7d002e0a4800b03ca0b3c46f4051898616d2005c89303c205240288cf700160d9446f8843118e235c48741e38af643b20f0c1e1029305243a541e190c2078414388de83c307843938eab03ca0a04141935a839b1b9c014414984f607920a1c67d100d03fe5508de8803b2414550846480334e6c7a18f29045a3722009c577098616b2005c5c50016004c2eb80190dbe22c400e40eb8ace1982047c4bb2a5101ee33e8f1480a30ed448b404f82fe05ec6d8404da286539201dc6c50c8a1b1a018c1f9114500be032803b0c022222016c6fb005300c46dd845f00a23ad404780311b7600b476c8029009a03a4715806b005e3c244009045211a116c3c081e3198e332402782210d4237c475480912176010406d83d11122430405f82ab076e0e7c08180ff00b31a0c0e9404f894e014475a80311b7600b476c8029009a03a4715806b005e3c244009045211a43ec3ff87ad03c617846628f0f00b21abc7898609009e3b9c7808d431cce03bc6f890bb11f2089202cc0511d6a00c46dd802d1db200a402680e91c5601ac0178f0910024114846845b03c617847808d431cce03bc2628df1012242ec01f8be901b5013e2b58d652606127c24e84c901de4872026cf01011e00bc784802d1db2455c78980511d6a00c46dd80591e1e1c2c763807b009a013c7158e7d066a474203dc02f1e121c2c76380311b76023c0168ed921fa399c03d83011d5101ee0148283065e017e2988f7c80b300bc01680310896111c357930480a300b476c80311b76023c0178f090bc2183402888131e260164773805f226a40c434a93051e1d017e0188dbb005a3b640178f091e02017c75481e100a2023c3ff88030d1e0d34679922301de38ac62b8df080b300c4017802d17b500c60178f0900b23ad402f803080b3023c0178f09005a3b64663806501d6181c3058ee7086a3bd4780807b00b23c3c2308b8d1d52094c444860103d101660178f0901d6182c77384351e021824789802f1e121c1402c40eb805e3c2407586950d3e1a943548f131e1e3bd478c86451e021c1478b85f90fc619ba075c02d1db2023c0178f090bc218cc0168ed9005e3c242f08801208a023c78087051a863c5c7338bd906163aa2047c02f1e1209041258ea91d8e0c0c78b802f09123c2203dc02f1e1200b476c8037007200ec6f88e671d52137c63e402f805e3ad43128f0100f6399c18080ea80f701ec6dd81eb011e1864789807b1b7610dc773802f1d6a00b476c84971f8a1ebc82291b308c2118c78795191be1023e03d8dbb011e10dc773803b005e3ad40168ed902860c041818e671e2e34143d087ad215a478410641439d8e01ec6dd843f1dea023c21b8ee70bee00bc75a86411e321ac4789849704623152075cec70616082a047c07b1b7600bc0478eb480f700bc75a823301d63b1c0168ed9005e3ad478081491cce0734754825f00f601443d185e70285073602885ef045a1e8a0a4c0eb1d8e00bc75a83010c49050e8db8f0e80f700bc75a82331e263c040758ec7005e3ad4028807b1d520c04733915f0e8e1a3c46240eb805e3ad40168ed9005203ac3c3834d028503ae0178eb5005a3b6401480eb02921eaa075c07b1d5200bc75a823700a200b476c8f0122423c5c0e685b90bce08240758f0e839b00b476c8d430616399a0a4c74d02873fb478040f180d2073406b40eb853e00bc75a9129276d01ee146802f81d6399c03d82551d52096c6dd82591d8e078c0778df101e21d243c0802f028503c60748495099500be0168ed900f60954754825b1b7603bc6f8802904b23b1c113802f184e3c3c13d848318b503ae0168ed900f6096c6dd82591d8e0954754822704921dfc1a683ff1dce10cc0a1407b84c23aa40a480f101d636ec0168ed900f6399c019823f08663b9c029832f07ea31047878ec71e2e1ae4987426181d636ec66380ef01d237c4715804100d623d2124c243182d05260758143988e3bd2078c0eb1b7601ec733818102ea3b1c83f8e7c81d703ac6f880f303d503ae0168ed9198e199c75485ef00ca4bb430f9393079a0c6403d8e67006e03ac7a782ab10fa10dc0458ee70292) (q (ReplayFast.packedGroup 6 0xfae11f8c3287d31c8421040af815e13a41f488e10c4a2442057c0af07d223841d185e90ad2068c1f883ef07d623dc24187390bd10fae2f4873907d5120e3c987650fd2207c5f5937b0b450fae05783ab0bd215a40d183f107de1e4c34187650fd2207c0848beb0b463fa438e809f094e1b4c327927287d30fac1f4887b19ae24643a380af0bd215a40d183f107de149c8e443eb8bd20fac2f480af0ad20fc41f781a30e7247221f4c5e90b1602bc2b481a307e20fbc1d586830a821e4424181090ede20a43f581b31fd21c742d1809f26f61b4c1f4864f094e23dc93989108edb1c0c01444e989d217a23a3c7470bd11d3e31d86c68e930d8c8594683815e068c1f883ef0d05198e269930884930efca4b41218a2e1b3428d40af815e048448f41b78796165c331877c825706dc0958749001609242ebc06d0bad1ae62cb822503ad0486090886287d714cc422412187d6048467b85330d711d362c58567077e3652090c3eb024213a629689108243338c47081bd074204842b383f107de1d340d2858b077e13a43c981330f2e36440cc474d837a0e043a692c310f51d1e2c387468e9b149c48c474b8122065c9b1803700411d262cb84cd0afe069c0e881d511de08941c8915a8d7314b441e46a18afe3f8a1f5c6a107d6218a331c00b03a50fae48c85e90d7221ec2cb866311c20aac1e5891127720fac3e587eb016a14dc25b88f68cc7189433147478b1223fa39cc589120d1cbe26a815b022e464235cc58b0d711c662c484a28df705340f246b9834a0fbc1f8856723911a961e8824b039d1a862f4858707e20fbc2b38caf23910aae1d883cb055507961e581e5232917a6057891e87d70fac1f885e88d1b15e426085ae8d072b0c2ba91a88ab720843b38ac3114a3fa2238c59321fd04960928021082a13ba167c3b70eda02b47e780b3059d02be05784c3124a02bc25e88f708e20e942b8855a8cff0d7c5fc46778de607322adc3eb07de12e432b927122d102be0578677230e218a057c0af10f6156c2bb90c28ab711c4057887b12222fd49e7882b108a1e7434884f1119103fe20380ff0da64674a89864f0ab64212322c355292d18ce3e7938688e3191447086330cee16542da84e50e4211c233bc0af10f518ce057863310f519be39094468ccf16542bd85b28c8b02bc25384bd11c223dc1f583ef10f618cc2b980a708de1efc3b78e168c670a3443145a58b4a0822274c1a507e20fbc2a0877903910fb626190ec815f191405781a507da13a4319466399ee2442319c63310c5181e3cb85f386be52d21f6c633034a0fc41f7810907da17cc331877310422fdc24185710c0e0e941df835f180d181e42688d50cce233425e8407280a02e42798555113a1b4c9a083a90e3117ce08486330be50fb61f583ed02f205d476f86071d9d199e46a8c03119918ce0d283f107de15d41d587930e9e1d943cb881f0ee62b0c9c3871b2106042436986330cc604dc0bb92e511aa542446c466383920efc47046338212216c4644607886236c2236c579188902be057846d098616d439088e088db02bc0d2846d09ca153c2c286070c66491408484e999ee24441f583f107de15b436c84e88c6712f40d283f107de218c2ba8793103e4ccc3279341249a2442303c0af08da12f486f447191ee0eac1f58925097211c2236c64508da181c25684b311e1181e47284b9120511b60d283f107de11b446688e5106e19bc331863317ee1f0a236c1a507d60fc41f785710f261edc236846f0cae027c46d83230ccd02be05785b507d60fb4774842d1db511c60538470815f191405745078f264f92272c57920c102be1ea80af0e4a130c0d285071232148c30385750ae21392303c3a5034a0fc41f787930f2e207c972870926e5141e1f883ef21de43b4488856124ea2fd2272c84510c623dc283891087b30e8c891437f86363d12057c84507b20dfc31280af1216139442c88fb0aea0efc0d283f107de16442a085d98ef248b2272c57b21da129c25e8632815f0f6442280af0b22181c47f40af8aee0dfc1f583ed09ca176433b85750ae219fc20380af1a5634b47c7885d0b2613349a684270abe1154092467fa1de23b233bc4e5034a0fc41f785410f221e74414937328de1b4c327919d21de23b429d92a3024e22a442e83b309e22ff446045d986fe13941ea90de89cb069425e84c309ca15c416f88f089cb0e941f883ef0f2220a49b986d309ca45a460088ec89cb300448a437f834a0fc41f683ef09ca19142ec84a7097a19bc46888cd0ae20dfa337cce30ccf199c2ba857110a1199e0d283f107de15043ed876f0e82198c4728e1710a9198e1f683ef0196128a2ecd0ef123113960d2891909ca129c25e86330bb219162c889068c6706941f883ed07de23a447d85710b220dfe065837f0fb5139648883eb07e21b642b684e50f9a20947f490ed0af6218a312c3eb07e2185e36c856d212a2fd2303c3eb07da3b7c767842d21dd141e09090e90a9a50121ecc8450b1e06941f883ed07de181c3a787d30a12141c09981a507de0fc43c888290a821dbc3a787990bb2185c1d283bf26e61bf41ec46178c4a238430b89108c4b0fac1f68edf1d9e2b0c2188109032d181e0d285d90ae2181c488461799c6218a303c3eb11ee101c76745d98ada17622f9d24510c517a636c856d09c9) (ReplayFast.packedGroup 6 0x47608880af023a0ebc19283c9253a19bc5d982dd159d0c9608880af023a1e8c390923f0e51047637d8b7f05b6047450b8acf0fb617a43fc411d815e04442ca87e307a219fc192869116fe1bec014868d142e213408e8b908df7044495180ae8cff1f8c08880af0df61e045bf82df14f20efc9518a150bd219fa3c0cbef0b2a0f440e980d3029a1bec0f980590d222dfc1d282df16be28541aa8c4c8df7214455882dd16f904762ba936717f21dbc37e882b26e504460578111023a4a4c37d477996220b44567411d976204440579293023a044405787290f021de453d4781974e1ca23bccb45142e31742f4c5e90ee51ca63cf8b44823b2ec405781112526044439480af023a0442394c859015d044608887290ef21e8416a89d9147a1d1c586477982221ca43bc8787123a0b6c2b387d3077e548c3c08dd317d6282a3e9c9b51456200c536478796f627f44028b708ef31de45bd8b250f0e297a3bcc2c913d22d0452487478aea184a394c1110e522dfc16a8a3d161a2c0c2b395228e5324745bf87e30e52099c08885670fb653c43e985a310861fa2088c0af0e5204443a387790f420b5416d89d9161a2a1c58180eb0fea1e74278936910cd1e865bd8af513fa4af45b847798ef20b6c5d883d10352285c1d987a10ff91de65bd89fd16e2159c33087eb0ece385c41e8b6a8e8f1d1c3bc8adf05922bd23bcc88905920b6c4f48b41152e15d43bc8b3491132c944fe82c515622dec5b888038ace1de633085e90fd50446088814785aa2dfa088c0af0fc62c4402cc3d104de0edc3ef80590d4a092c0a68e1d03a901660a3811100b11ca6444877911161ca45bf82df175e285440180eb17391de616a82d916f91ca67e984c5123a1ca43bc8ef691172bd416f8b0e9113222459282df1685222616482cd16f921fe2e0918a82e3018c0b8487b981642ea439c64f26bd21c63de866090cf2d5c95e8ae88fbf0edca3d46fb96220b045a2411d823a4a5c08f80ad0df517762ee87de8ee319843b893f490cb159c2d1903f0a75218e3b38fda90c3093ca07485d875213a242cc56719c629ec5a280c9078a52f497847458b161d1462e411d823a02cca96485586b63a220e2c0cb0b223eb2057c9a3015e071416a8b108ce7130c87240af826a19cc05747f98ff229ea339cfd30ce5214616f82db159921361dd8b60907f1c4c7a040af838a02bc3ed8a7b107e181a421ca7b107f3f743fcd22d173d1f6e1df8a7a8cff2e749168a78815f02bc0e281350fb60b3c16d8a170cfe0eec567937716c119fe33f8b908fb704d4057883f059f15ec16740af8fb60712001c0af00051cee057873a8fbf02bc3ef4737815e1fe22ddc0af0b751776057873688d30edc23441c5934617745bf81c5026a19ce50b8673108521161b4943d0706329a421d3cf1751071641f8135142e071440ec721075a491a0e2cb910e42385c3b28fdd103a29ec5db81c4903b029c39081a90b2a0f2c6779521288e03045ff9263012e175492541c5903a210c2c88b3516ae0f140e24843a6ae420c58c401d803a2412404c5910196202241fca17176650b45c8483d87a206a433683b304de42c4900926911d602dc11f9353182119ce25e80fe8bbb04d42ee8b7f0ce60fa406e872114f6207471646738ce62ecc7e982d9162120de21c84ec8ce704d43398a7b06460f2404f8bb317222e7c2b886570b22032c3ca91ed16221edc1379049186619ec255483382fa39fa339ca7b01ba037c3398e27103b03240658b3484ff09fc07b481381e637723eec4410c4e45ea2eec5dd02691f0e1da84688bbb0a345bf41359762268c3e181350bba0b543ed82db16220f442b381a9076e09bc3ee87eb0fea20843ce946f103a193c80988eb159e2d84059839f08a20bac12545dd8bba2dfa403c26f076e0f440d490b124d24a6411f82b718220354069880726a5203605c8b86900f152412c47c38bba1f0c50b87e3173e201607588038fd620061d990208ffb2b043f3c3b3042607c4332907c8fc71f6c5bf47dd8cc22e7a3edc2c916891f0e3e18a168bbb17745d847cfa83a00a23d0d0210fd603aa2eec9a30f4217743919267173e2c445d987918b12023a2eec7a1026a17743c88fd30f9e1f4e25884b717091f3e137946b079648d467b93c713363f5435d8eea8f231e44299946b0a6e1fac41085670e621bcc7758f010d7a403ca7c8b108bbb0f2c0d48a17075a1f0c13790b305f60a542ee82928f872e7c95e8b108f67027c08486d30c9e101ca0447b186de42fa3d0c7a102691eb625380fe8f472d141668bb28ef312c43bc47a187962d147ec879f858a2b3a3c8c4b1173d04d648e856714f604d4a918b9e826b04d45bf478798ba3f743f480eb16e1184e309878181ca03cca49474785aa526a09acbb10e8e29ec09a89a28ef740843f54747934629ec5a2874718b904d62c5877b159e01e43a48b61026a420c1ab87750ec214cc0c5477b8ace14cca868b6106d242ca3bcc4bb17391d1e7ee87e918d5087694d821d00de464a39cc3d117de074c0a3824a88d315ec1908fcf007e0f3c2348091213d127e120849e8d070f1c1b492348c4b521c41445e983e24cba257c579098231d2081c103095d15061af81e689d3493c81f88e2895f01bc0b64483847e0ada210c3c5095e0344a9343f18da620521f7c0dd1c59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f2095c0cb1675047608e879b042604ac3368ccd03a2230425f87a08cff423c185905683a304ac08e81d1111d04ae109812b0ace1f8c33f92ad117e168a33fc11d111e13343cd83b3025606a42cb87ef04de42c41e89269047e19fc397902e8fdf084c3f1812b0f36223c2b384cd1dee3c0c3f788cd0866214a45fc7eb0ece22fa08ec11d111d2336299898a911f04ac109888f16f2235450048c98f8a385a460c0dd0fa638b2426c52d16f11fbe5b694c316ea21342c4866117be1fba447c4b116e9200e42c8ab4900331943e28cce8fa71f4c4648a5a8fa7032c0668a448d7f110401e84488cff09bc1d99201052a4d3c35f8c0b03f219fa3dec3b31ffd1dee1d981f106ca4dac86385ce8df3049ca0345cf8766286a29ec6270c361122109c3b30256166c10986f90b9e19b49b881d10ef609bc90082950e4e027c0f882db29ee159c3d084a70b461fac3b394cf0a791e8666590b10d863bdc342868701da223c1578e2c8ef7084c37c85cf097e07442cd80dd0e4e1da677b80ed1c59175e08d940488271b742094415899a145403890fe83a3166c9b8866d0afa13341d981a90b2e20f42af845524c60e340e8847b053107462cb8415044a467c0e885d70041173e10986f90d2a1364095827b0b36173c9b887690ef60a7c3938ccb1dee3fdc16d8f030f4236f421a843b087e3ba476d8f0b0bc23524a9a8eab0dfe3adc0f88bcd00511e8607480ef1c5a21ec6f9479b8b361c9a3bdc5cf025623023b4c4b1096e29943a38a028b9f084c37c84cd076604ac0d485970b9e09bc85883d124d208fc15b82b3269e1cbe12086290c5614522e7c2130df2166c39392cb099a1cbc09390eb0b9e214a397c59b0e4e3c0c29988028b9f189c37891450b9e13cc349842f085a1b1237cc213023b047422d84cd09b209ec2cd872d27f2101c76d8405280a0c2c755411d8b360472309c2df05920b6c54c45f38a66264a29ec9b90a3f548c5074213876623442b48613042614f413785f30a3e19b49008295013e07c4a6787670fd6198416d8a268a3f14f41d982130a3e23422f9c59b04264dc429e88d10ad2184c1d1872b19963fdc466872f05be50bc52a451f8ef615a430983a30cc2299425b837d014e168c29b876b14ee14fc28f86f88b870eec52b453d842623442b4861307460ecc2e182c9148e50bc16d8a4314420b941b281f11aa60c3436981091f9a1da43b387cd0fd63e3429e88e28b8723442b4879b0f7a19843e9421391a2084c2b486610fd6200446885690426198416487eb10421e82109c1a9076604ac2e187d304de0f4441e90b124d208fc15b934f0cca084c2f947d385922cea2e1cb9b0a5a1f4c2e18ba48e5f1cbc3cc48df85be236e1648b4891a3234409585670cc21fac4108bf51425236616489ea895314b450444a38b12113c25484a291ab4934296862491a304ac50745fda7f217f4a0348cd85be2eb2464c0c91641105620a80b7091d231e16d82c91535231602090c09183159c46086130592293a460c2c913d922fe5b68e17140122c61b991109153112422185f5082d2296034906291470edc7e7489d8b1652420b2c2c905be25ea0aec16502ba00823efc1f11fa904763ef811c912b0d6c54e48938a8a480a448c5bd0c36105c223488b85ca0d3a444c26701b9218643084ca90cf03b40728e0890b30b6c1628b2890a33e8c7a88fc1046a43e2426cb75019a2ca2273c6d909cd1f7e25d87de85eb000417a40b3815a02ca3efc4b7172d1e865fa8b3e8a5f12c4297456b87a215aa209c413211d02ce05982248e9b09bc1db937e8be70b6c56344b5903e20a47ee87bd0e9905560aa84b4828f02b40a3412b8256162c3d087df19ee159c40285a10fd61fd4410879d0be62fd44cf48058a5a14cc4cf47df8fbe3fbc08f91ff252e15142a180ad0042055428b8067032d1e86095858b1fa62db42b284b70b461fa47ee8c5d1652166c9b881a71fee2d449fa8b748b3b14cc29689948a5f12dc5c5412b9fa616740958a63129a29ac29984b70a6e1fac4108cf717ea29da095c59d025633dc094852e8aff11642e785c70de10d2625b898c825716741db87a116f215fc1a4812b1f9d1e864c585331fa62db425b85370fda1cfc3f588210fd241249658b5106b615942cd81290ff22dd45948589019a1e842528b830cf61b6439387110e2e18bca1c452fa5961fe42b38803100a14bc421c2c9167d2016a7e83a505922cec58e858906a6079a401c2c912f91ff61c693b910951fe62cb83d103aa074c0ad824a8fc712c425b8b668fb714b452e459d876e06f47e9859d14c629ac53b84b70aca117c3e9c7eb0e5f20845fa459da58a0544397407d82aa01f2239c52d08e512d60a5802088e712d42b286d90cae3a8c412882710521f343dd87bd0b3a14fc29e8473251e3e323e0c021065e4a923d1c4270a2d1e8625b858902221f04945474b80da0082397c72f023e1d2c94b41e183c23c823cfc3c7288d1e1e1e280c90a5a4bc23c0ce0501ca38fa3bcc99b1dd51ca611f86c28d17086434546fb897a101c221410382060ac233fc8f5056919be4cd8f02898b14b458344ab88a608220a3c0b300410476262872b1ded04462c480cd0cfa12aa057c0af022204740a3866f21460dd43bc466f823a2c4416c8bb28bd30dd48514147828e2c42192c3cd2519) (ReplayFast.packedGroup 6 0x1282183c3b7063d0bd618382f48bab0f1c2ea402f84a600ba460c4071875170e1df85c290cf0024057486380c234ba228c26f08a1215e1e68c1490a3407413783c92a020ebc2d6484b8722303a409c3a318ed201e2b18bb88ffb0efc60347ef91d629ba386c35b0e190a1e1d982868f3f0ef41df8a4e8d7b159c35e47638a660d7c1df86c38ace0e940f346bd874a150629985408d730ef459846b38ad20e8c0f346af8cae51ba34fc58914e514fe432853b0cbe14fc7eb4665857e25b2311c2c112dd182632b8b148943128459382d915ad128616682c115ed11d600494e108a509e622b827888a7538c594444585aa2c1220bc2df05920b54570405784de015a0c4c0e103125402109c213011218fc1f7d04d0891084e044863f04250476410811c87d733947de43e1875654ba170c03d082d0a9e57e8eec84c723c447a808a823b49b44314037a09a4342004c11d006e499c1318037023a0a9ca24800910ae4e8a004c11d006e002413182a728920b8433684bf0d8e1b0c2228437087a02dc058890f0f3e0f840aa93a9065d0f869d0916d0a350b8608e803704c65124716888308e90a9e15380dd006e514a131c0370012047417083d504f60a9c06e83e701be38b41318f1485c319b4a2142a7806e2342004c11d006e0f9c1b88037023a0ebc1f283c70796002415380dd0a5e38b477b80e501d237cc6de8435271a2e4c21f8cf707c10a9e00480371e2a04741d783e507960f9c1ea827b07de098e11382a701d236f413182571e163adc34f860905c2349a1f0c56708a639341f58fc309423e8a01dc9cd00762faa12fc8f70a3500ee55e80a71399002608e80370012512406e4009806e047442b8037023a2edc00486192252074401b811d01be1acc8b6869304e600ec0b083cb29124e8421b851a82c323ac1d78a6f07c100ee08e83af052a00dc12f4009806e04741d7945f006e1ae406f916d001200ec0b0938d210e1abc14b851b00c651ca0b0c037023a51ac9d0851a80131ae493780092912093425385670fdd002601b80df00121abc3324009823a0f2c2cb81d702c2002401b83e703a223ac537827310961a4c0fc862317e20a5a35cc11d006e21ba01dc4350c4600ea12fc25f07cd1996a2a80f501da3662222c867102623021f5c8511c99084e1ba826a80af085c02b81a1073d00de08e803725260fac08e80370b36084c81c80b704de0ebc14a83c9203a1fe461987230d6a111485d938329b20bea222c763121252221f5c11d006e07441e4826f075e166c80e84450e460bec93490b107d641ba222c037023a40740e883c904de0ebc3be87f9028a201c17d934f24d24224858906f0d5a199435b86bb0412010c00a862b0889127e13783af0d710bb60349064842719b439141d181c2306c0c4c64f2675015e1768219093d00de08e83af00ae00dc25381d119ae03740a286bb0d7a472c9bc821311c60dc4095818884270ebc2b38a9b042623a42968745037a28a2233c0cd144d074601b811d075e051435d88eb03a20374a3093ef0352165c1e587fd14de0f7a0e8c11d0e62015c9bc8057006e129c08e8145097e1df40e886bd0d76093474d843b086a4e84a3988e30ace114c2338cf70602302c8f341d18ace074410945ad85f60a4a229c53308a511d62b3847488a714b44a4874512ed0a8e495924d12b100de02b811d006e03742cb83cb19ae459c85a41f782f63a42090c4250c36146a01bc11d0546240c25884b7210e522448680b1006e47fc1974037823a0a8c02b8903075e421ca44877d096212ec48584b7121a00dc1ef83c70cda34bc9d0806703ee1ac431d843d0c6a114c4878121041107de0fb8441080e167201bc66d075e00dc48383db23c216b4358863b087a18d4229820909a6243c21b8516921f150c88645ad9d3633fc2d6490d858a2caa485c2c51671241e0328b932396022a481ce210efa04aa151c057054612c456342a380ae04743be8567075e3884a44890723962e4c75682a31205241e0e88eea8427159c1098a9a920b38bc0728dfc88eb11d43f749039526032c51041d18a660742480c99314d654345aa48ff99a6273247dc5c1205923a61d783710ace53dc54d85a30e8a1fac43189a8918b38bc0748dc480af04741d788c507be0e340a280570d761f7a18fd0c9028d015e34a811d075e0f7c1e580dd078e0e341c5822704f65224044808103e23f54186866d20c614bc1e383d51d7a388473a80571d5a52fc8e7938b11d23bc401482a7063e2c5a02bc2a306360b8402b48f98256388202dce751d5a3b347768ef100b646623abc5370eae03da47bc4d30de111ae0f8846b20110276138809c91eb00f401c84ee91e3018c033926491df14cc4a648ed9c5203a46dc48e1a1e6302c47048e989621742472c51b09a6407a462c36f02391ae681c88c5052904ae35c80c902551ae653980cd149d002600b800928c21ae2471cef9046a3aba470d44d02cd2346a24811c9183219c72148bf833e2f5422348a188821124430c03d0bfd132e26588611b9208ec7a1488f9d42223c122822b1e8d223e7b7822f1e7105be0b78d9d1b5a06146d8488385ba1712429c5bd23811fbe51887451535138e4418eff09c63b3a3d0d04d21a6146a01dc6c500761a4a109c21314611cbe4be80c9019a251a109c58b114231720e8c9510e8a)) (q (ReplayFast.packedGroup 6 0x7160e286651311071616582c312c906ce0e289a5109e20740d9872124cd06ce0d9899291571c84a2441b391de0ebc3909449288e0e3449d88ab0ae61dcc1d58767104206cc04f926b053123be14680dd0256266425684c31c41207642789a5038a207447748ff92ea4fd44b848ef92de2196160897c909f26940e28865110e262c427899291a35174a5a484f8ae22664427894d059e24ec9b387670f3213c416d898326ee2582427d3610ee63f74410879726e651bca5a86d30c9e0d444278540915b0eac50c471f8db21c7a443c70f12f921e61c2827525b92196285898a90171ae46f948078cee02ba37fc029201e3bfc37f8f068f1b145c28d84d3203e4f22387c2c913151c3616f89548a830d744b042d3a5ee112a0b2c16512e507164d28541134e07144b782c312fa0f241698fd912c11ae605480a7125907164c989a7038a1a86166897c838b07144a6828d0d41071613783c90cae15c4a16893b0646027c0e18c33133219ec0e246a18cae24ec9ad809f10a103ee07d80028bbb0d44a5a4541931614e616f89a68a170b544b742ab87660aaa11dc23b0a725432244c56728dd11d625884888837106c20e85dc83cf159c0f3423b87861b9c28541e783ce00ec1a9823b17221f4c3f5882117ea33dc5c7423b80762db41a9803b17221f4c3f6873f03ce33dc5c786d90e1a1cc45aa41e780761a841a9803b0476281c1d281e71722161c3e987eb0fea1d9c410879d299e29aca37937516aa0b9404f85410d720a143078afe847700ec350823a864f201c3b2423b8076202c5b68a070fa61fb439f87610fd620843b387e90f1a14a45618fe902121b4c42d8b5502721b9c1ad818b064e1c3c03b8201047618bc23a8abc90170d4c01d8b90900f1f4480047d38b0e2f4a3bdc36527851cde1b292768c970b9432546d586c6471a340c7d31ab5197603c93cc8ca70de41be464b90421d9c975462384ea241a307c3b304de221c5da45cf87260e1418842ab83e241ba01dc353007602bc294818d8b361c9c781403b86a600ec0578353096e15940c687310de60aac1e58fd90052167e3738aa8855714a42b2837b05560dbc85988d106ae33dc53b42ab94625434554418d8b0e14a42d087ed0ec201e40f283610316063409b8a570e920b1452741e582720aaa01dc3530076304c25b81e5142e27742c3886483cb13845f5403b83ca15944338529096e161c2cf87eb0ece166c391886f1c2e00ec16e8a1c83cb15944338529096e161c2cf87ed0ec21fac3b3835303ca1bcc70b89f502721b9c43c835b0212173c155803a8b9f21bc1b78f770d76173a0f2c8670aca14a425b85870b3e1fac41083af06c61d24172864b058a23fc3bd8d530c9e1b4c38b418d831a062c084813303c917ce29494448b3319dc52b41cd8de607345a8453f8dce295a280c139026e295a250c5010f2511161c58cd286af0f145f6435380120d4c01b82d515fd0d4e075803716d9079e1d185690b160efc40385a103ce166490d42ab80f20d5c0c5429f98d640fc19440eb8a5e03ac2cb8009006e2bfc2f98567075214dc3f5876710424abc9278a0705562e3a088c967257624ca075c03700122bfc53585f317164af42b380eb0752162c4808a070fd613a44108b8f29f21b4c3114037806e04443ca803713310446004896e806f14bc088803705aa002416f8b14806f00dc29f800902221a5414f83a506a6111214fc565053e4f2c06384450b1219843f487eb2092208425284a30c1e0b54456946f26e61974329868110161b5439b41118a5e128429f80370012165c08883d115f22bb4299835b03a614dc09987ed0ec24e440c5807915151286965853e86a7162425088ef0fea0eec1a991e292170e94a97453f921614fc4a6490b8a7e00242c5896f121312dc43249038cbe28fa29fc53f12061fac410800911f1241e1e690aa9207166c48187270a663c0a481c52f0fd23f742c5908300121cc4477c86515d914fe29f858b096e23ba31ac6870c69086e10d82b491df23bc29b40578002015a403c3a31206201c972876502fe2cda481cfcd0746201c0c292e48c6f0ddc5118ec88a7f159431b4037806e14fc59846a18ad2281a312c4bb0c4a0ca2311c12d10b514fe01b800905822bfa23ac36f04d500de25b8037022302a42b2853e806f044401b800912c62b84a168657139e543c3f588211d461b4c36c8add025a1a82088c475006e0b0400485650e8a188c08894fb0b2e0aac35ac5330a5a25a2088c623076204442cb82ab162a11cc58541118a6e1fa482485650e8a28fc0888a388c47188c35a942d0a6625b235ac5331259188e29b87eb0ece385c16689da806f002401b8ae30f2a2cea152c0a9296100de23a8623006e0a942cb82ab10090a9600486b50b1212843f48fdd210223ba01bc3b10012240c1e5859727a6074c9659289054a151401b4903801214dc3f588210fd23f7435a908111f314ec52046b58aca1d141608a388c4700240608623182637b2311c5330c450a967758f031d5e1ad4152464b8a6e1fac1d6882113da14ec08e8ae288b3192c22c48f78a7625b2152c2a51df91b164fa80ab15d918d631a86c491d3037447c48e385820b3458a464b8c960e7a468cb1d2a1a293a455c97d133242044a6459982ee1662403c569184112862b288aa882f161c403431f882e) (ReplayFast.packedGroup 6 0x79411d8a4f026a258c004919711124bd44bc880d12ee1cbc18586d91c9104d62c583a909d225dc09681350ace162c2d087e90fd63f7441094f90da6216c47f423b949e08ec2708533082d08ee5278c6b0fd23f7411d88670256356a11dcc6b0fd620842c5823b05ca0d8c2b38ae3075253e427486d321b22cfa11dc5330ace543458e41e58f3a17cc1d6829f0012219c4bc858703ca08ec4bd892f0976325c96b87e90fd61b4c7ee876723722b0c4b88109105908ee0f285f3053e00244bc8867075a04dc11d83c705ca0d8c7ec89fd0fd61fb43b08cd30cba26f211dc23b026e161c23a8b1683cb17cc14f800903ca250214fc3ad0b4a162c32585330ace31aca8687eb053e0b941b18cd30c4917ce340800910ce465c97a89790b0e159c08485a10fd21fac3f687d10f9620843b087cd0be6139c4bb45f38ace04dc5f685f306f21c6c37e8c61167d1f362738a468d0316942c58ae3011e2d22325c97b011e258a11dc1370a6608ea14fcad5053e2c6a2d2c941149a249451944e180121cc44da44178b1627a2202c5330ace192c634428b8db2209427487cd250505961d284e8826b501c4bc403b80f6059401d8867026a0632144c2210b4900ee144803b03ce520a144c28905160b5448f428b89622c82144c4bf11d105962cd807b26e20c7c43381350766002413d872d0cde332c0b284d903ce116c2038edb080a3aac0f89499026e39fc0b582e5082e129c144839f0772159c5f6428985160a2424744178a6e1fa47ee94ef0d0104d627c897880f706f403d813527822ca209ac96d026a01ec3ce897d09c225e420b8fd303cb25e44fe87ed0ec21fac43383ad0b361c8c43789ed12e62c740f28a9a92e70b941b18cd2882f138420b897313fb14dc25d89eb177e2d0a4b9c7eb0ece27b49638ae289c300244b98b4909c22b8a4b9c3ad036e27b2312c9eb0c4a273a01dc97300762c7a4c0d2bd166504d603d896d0f3a25f42b3859b130204d420b87d30fd627f433689ed29da0d8c4da49fd8a52161c4f4c9ed257e2b8a20bc0b5082e26d24c0c3ad036e00244f68ae3257a2cea4bac92f12c64af44ba496d80f624f60de8b2892733f4c0f344e18976138496349258a66189240ad24d157d15562aa8814922f0dbc1884873825e471a402c3a90c4a493c50847b197d64ccc04f88728eaf1d5c3d886d911aa4d4425d896c8f6325a47fc899c8eaf24b431289388e9f19842ce4581897e1d3a163c4b1127a4f3c5cc40cd93b64f3c584407b819a06f49e0859b058e1cac5c18b7501be01ea163d4e3058a22c455a40cd858e06f406644538cfa2dd2066c0cd1316033450081e7119a16045c182c5156a245c22945818ace12eca8786250fd62be43e592f510ce465c08484e716f10336066837b875a166c49d8cf7100a0dec09a80eb836e03aa1bdccf7133e159c2c08993096e0dea2c0ccf7133e1b647e9858112de445ca7c81092501105e1e58363293a4b02066c1e7124a260420b80090cda3f4c05785290962033416289cd26d6027c3ab80770c7e1ec220bc58903ce0eb420b81b713d2276220bc58903ce02bc4f489d90b02465408482c1161612c436c841693d333dc16089dc93b327644ee498183ce26047e98a0e9303079c1d68981141e06de2c09195036e06fa4ecc85d14252606057858713022e6c42e8b04930333dc50749258b361c8ca3582cd143906d62be8c0d080e4cfc2aa81b509e9239e9268980919320843b383ab17d62b0c38e809f0212193c47347b397d62b0c38e87b30e350b1e0de89d9058e079c2b486611192264a163c569058219843f582c7124a25bc4c5866d29da0dbc1628960924b0b1c2b486610fd61d9c16089e90cda219c2948beb124a027c99f49e98ad219843f588210ece16241d5880117d61c74585809f28650b1e2cd872313d2262c4d3886f058e25824f4c5690cc21fb43b087eb10421d9c16088e310ce14a416689e893b327640f3899893b306f45ba89990bfa14a44ec45fd9332166c09a85fd279e2e6a4ecc3ad0b0e2efc95f87eb0fda2c143b0811d06c60dbc5ad81e5158d249664b87eb0ece06bc66789d9124a2de41b7925693d3269c5c18b1507562fac561871b0e3a027c08486d30c9e216c8928b6503ca2b4a4ecc3ab0ad2325c3f588210e361b4c3b38ac302121fb43b0951716f22b2c42d81e516b925261aa8948936b1bcc0148b1d0dce2d124bcc5330a4e25e2325c7eb0ece208432549a98a66149c49b4995815625aa4c6c0ff1335256e58886e715d925665c886e716a925462c48a0e82b305648cf427184e24632325c8f3091106f616494df10ce161c1d9864b13da0e942748b3f232e06f43cec1e712f9192e29383b3192e1fac3fa879d05b613c454d8b1d03e2192a4a4c6e71911251e29380ae927b12ec2588a0c924b2c2c8b18a12923f12c456d4919823a1faa48bc66d26f904962be8124922b1a8c76045078ada141a11cc915047209141158f5284733ccc11c8f1e922b3e04793822f1e7d244677d8db50306398a487ce5f1caa05f46ce490d80e205a2480c0fd214d23be31082088f9f0e0c612401b86c60b94a6286412626186c00d478f8de61f3c5b141df86e6169a089c113024600820eec1dd03be1e3a427c5950ce52076494813f126106d608481b489cf132427345078992141a332c4c917ed))) (q (q (ReplayFast.packedGroup 6 0x14147ca421b8d0e086a151c253061d02d62cd80b501d71cc439340b58b361c9c05a8cf70542000c41e80cd09f24e4407580d5097e101c96493eb261a463a075c0cd00060a8441e83d103aa073c2a784f92496001467b80bb269102d606684f9000603ac06a80b513360a8441e85870ace16841d384bf09621de2075c003019a13e41e8859b039e1c9c4cd800327221cc40754019899647ec00c42a1828a20ec06641e58c7218f4104410381de37b2075d475080103461c98102819b02bc1a980cd00060a8406980d506ad03360f2800906a60eb407580cd09620b8c2b383a70b4217f44a840cd83ca002406683ad01d60b8c77540cd819a12fc1a940cd81a202bc43381e500060a8406980d506ae000c1d680eb05c60b1c3ab80cd27220a8a163c99709760b1a066c2dd05a203321abd407019e0d5a151c2e30a6e1fac410876705460ef42108ccf100a26ea210cac90f222a121dec81513890d5e08d802085431df40f2425f84be145a068c35301a1084e13a918c83cb02bc0f282a104250b8e35a859d257a5302150c59b06a61c9c15084bf1ded0a8625889988427079400180af0b360d4c3fc80090e5a3c0c29680cf08be261a0f2c533031907167f48c791401033e26694128007000c39880ce827723dc4c840cf819e00dc27c803b00f605ac4a683c50ace079409d84d90389079627c8cf7133639dc09f8982838b071409f8c7e838b20d449885270ace173209dc4f9133604ec2b3921b0fd6207409f882111cd04ee2c384f9133631a208ec8391b4d033e01b8003007601ec109873103ce033c294813b232e159c3e987eb0fda1d9c3b08a57023a26e209dc2c11481047609c835b17d603bc0c540cf83ce14a42b387d30fd61f2c2c386d714ee13a427383a902124bd45204003807600dc08e81c500f6253400184f91336522c2b1899e80070e942b384d9034a0ef42c385271902540c36192b324361b4c3f5835106ba0afc15080cf02761d9c28e873500060b8c86c892d1aa624aa0e2c98b023b047401b803b00f60b2410981e70ace1f4c3f587671042071433681e514ba465c4d683ab1fd206d636981b483cb161c4008fd3135907162b387d30fd620843b381e7146a53e41d486d30e3a193c0e28cf7036a26b20e2c3a90b0e13a452e411d806e00ec03d81c5023a0792165c52701f507961648989128610844c2411d83ca24e410983bd0ace1f4c165811d136d07960f389390ace0d5c3e989ad0fd6545c1d5876710421ecc52e41c5806e00ec03d81e50389117e4ce82d712d1116e4c4808f12c907960f282138ace0d5a068c1e7134500de05780d1006e084a0dec5bb13b900de01d807b037a00da1f8c63f089100de00485a50012116c01b8ce307e21fac41088f887e3159425b845e8427084c01d83f101a2002435986f9140e162c9ab87730ece4b1c57f46f98012162c6718aff10ba2e3a359c6f90d6516ee2dd8b0a8d67159ca4584f309621d12109c21307e10e9e3f5876713322e6c50783a71609084e01d86b30ace162c9ab8fdd0fd21dcc1a9857d099a522c3309407025a22b410946b38076159c2c593571fba1fa43a7948a87e301ec1f886b28f3b493c533478794e619f453e473b801606721f8c3f114d51cbe67187c909d2299a1f8c3f10a5a1be453b43f18ace0fc2232d351257e1b6423243f180121a7c52085a107521fac274882114ee53e4266812707e11ba65208ff913711b5e4a694ff13711a06369869f075213a434083528d6701ec1a9894d001229041d485670d3e14cc2d087eb104253e427486d30d034fe453b464b825a501a068c0d1015d18960f3898e8b4b29042f289b8883714b458041bd8aca1692068c1bd01a2159c20d8b6d0b4a00ea2f9c9f90bca2bc22e6c3ab0b164bc490d85a10f8a01522ddc3ab09d1169625b8744883701ec20d411d87660e943f587f50b9a047207dc6b306a203ea068c0af037a0342279c52d173511d6048802081a311d401d84f30df200ec4668567078a0342279cb790ace1e1a068d2f101a22dd2270cb6f10ba2bc223ac07b083629ea144c4bf27f2101c36d92b50511106e20d8a6288e714b451d441b8012525220bc3a9255a13a214fc1e7134108ee0f3894a842714cc49a41e583ca0b2c15f8a3e83cb29841618a3482171484264810b0dae106c39d94810dd216ea07dc3b3123231a201dc93d09c201ec01d893d149e162c1b883ad0ace03ec11d8ce30426273c1d581e50a4e02bc37c8ad9096e4ae41be41e58756049c2c585670b421fa43f58fdd0ece2084669837d0e360b9456c86d303ca15f47f14213949e08ec2c5829f024e0dc41d692bb26a2129c369925d26da13cc1098cda853f338c527858b0ace24244f1829f2a061be4057429f99c60eb42b387e90fd63f7441094f90da649744ef93f513c908ee2c5823b15ba14b4274837920522b6a11dc58b075213a44848b2d23be26044f340fb80f600ec49e8a4f0b160dc41d6856702e603ec26c8ce304762b844e78897075612ec2d187e90fd63f743b38cd305ca2b541e1829100aa072a11dc23b0bca4afc4a3808f0df22cba11dc08f13d503ee07d8ae115ba12ec11d88d5139d08ee1d691df08e62b6207dc3a909d2023c59e405580aa03ec0d841e58b164afc56f91b915a904d609f8290807701ec01d879d047604d42708974826b) (ReplayFast.packedGroup 6 0x6614e829f0b16159c2d087eb10421fa47ee80ab00320d4c1bd816501990dee08f83b505ca0d9c4e4429d879202ac1b883ad0b360a741f14353853e162c2b385a10fd620840b2801906a60dec209d2bf13b10dee1bd80ab06e20eb42c585670b421fac2098cd31ffa26ea209c3930632159c1e192f1018e0f249ca437b81560dc41d6858b0ace16843f58821037a4afca7c86d306f60b9442d8405861e00040a9437b8db227ca0dec58b03790d4e1a992bf29f21b644fd435395e649344e9434394ba217451a429f816a02ac9498a1e849f3fa4a7c89aa82cb0a7c67b824f0b160b6c16a816515090a9605a89b908ca290214fc24f0e8e0b6c16a89ba849f0f5405a8a1e831b0a944d78a36803302ac00c836706e20d4405a818d0686047c7f791df19ee065c2b08133053e0d4c12787e305210d4e2c5837a868702ac00c836706e20d441a1858b06a6049c0cb813306f602ac09381970266159c1de83e507860a4414584a70fc603fc4fc43e593de4af45a543bd95ca1dc4578437b874a1ff21a9c3430b160634055801906ce0dc41a8856706a6093c1e1828b09c10d4e2b3858b074a52d43fe879902661d9c0cb81091f9a548c2544343815602d400c8371143d0a7e3ed82d508e50636055801906e20632145c4b101962272127c52d16990336270902927ea0de49278b4c8033166c14e828b0156067c091819d1e0636f47648019053e093c06642efa286088c30f8448851702d4055819f023e1fdc2cd829d1e060a2c25884f2853f055c4a3429da1661c9a145d4f70a5a2a2c95d89c6847b450c11e822282a70b940a981eb02250a260349402819b033478541eb835a188a0f3c9bf06aa270205ac0b507a202ac96180af0b361c9c41d413b86120a72068c52d15e502d61e89019015702ac001859b02764dc405a8ff70e4e332a05ac0ab10ce02d4068413b8156219c05a80030e92034205ac1e701560ecc001826f016a166c09d866d10ce00243ef87bd20263f5447581eb0e4e332c48383430c6d07ae858826f079242cc3a4935305f60c0c17786f310fa1564368823e827702ac1d9800304de02d42cd872324ce04ec433800926e20d0c66589068277166c00180b501561c8c93383b304de219c2c393711996241c53185c30d7902ae09d80ab03ce149c1a989a2815704ec1a980b529e207ac26c81e70156159c2d087eb10420a7c2028cf703ce105a055c13b016a07ac67b80aa83d704ec1a980b503ce0dea09dc1eb02760ef467b8289097e26344d44289877a04ec26684130afa0a220f5c28b077a07ac1f284d919ee105e2b3898b108224ec1df85cc87cb0a2c1de81eb07ca10162b3836305ca0eb42c585a10fd620844b794f919a61b4c86c893a87cb05148148998851707ac145437ba9e20dea1dec1eb016a25342c5837b92de21744cf428b816a25320f5c5330516162c3b1828b18d61fac410856703d60dec67b8af90d922de21bdc28b18d61fac410876703d6159c57c8a0111e64cca145c0b503d60ef48ee810919ee0f941d2856714ee0a2c1bd43e5816a28d420b8a5c877b02d40f583bd1372290434f8404877b02d41d3ca35135a4ab495f41eb8a661cc42b383a70b1616843f5882103d604ec1de812d280e02bc5f683790e3a1c6c32786d30aaa30321dec5672a1a162c5ae885d15d90e9e39883a703d602d452b8a4106b6192c37980af02d604e437382d11d120dbc51843a7816a29041d48a770d3e13a21bdca7727c229020f5c5330e6204ec1bd81eb0b16159c2d087eb10421d9ca8689f507564ccc7f481b58c9e06d20f5c58b0ace16843f58821075a07ac172836319a606f49f08a1283d7162c2b3950d03d620045ae41eb8b16159c2d087eb104254344f986d903d50dee2998567016a0deca78823b0b410dee2b380b50d3e16843f58821016a26e452086811fd108ee3f5876713724abc52041458786260a09dc0b5028a079c2b3823b0b0e540c3f5882106f6116c09d82d70d5e259a14fc9450a7624fa11dc1e706a608ec4c7829f12d6162c62f437b8e6205140f38353044303444d140ab83ce08841a994f10b42079c3f487eb1fba1d9c055837b132646e4362437b86a618944ca89368157251449480ab127d0d5e26885d685c7450c9c9823d8c52146a0f5c5672a1a53e44e8414585c613640a283570a4e02bc26693f9080e501c76d867f060a3aac764823d03d50d5e0a28f028693426ca3e434382d621ac06842e38b360b8c3958f0327c60b5435a42e380060f241d6814507c90a9e172890700020c3a150c657110908862b48565126507567d88e9709fa3e620e7c8631701044616a8a8881d70ad4158861910d10336037907a8187022ca399388816b0a84066858709f206a400180b50cde333467b80c303ce03447fb82e30182202c08840d189f21bcc8658028818703440ac84070afa0f4406186db099e42f427a812f0d4a092c0af83432299034627c86f3217a030e25f86350442160439440b5816a166c07540b58f3602d40f380c3035e0dea061c0cd09f2000c15086f3005202d40f3856727220f441d683df0352030c06382e312c249643f4899901a2127c43b86bb0d6e0a9a068d0490b0e030408886b9089e128c5fd84a08187000c06684f907a207540e7855101a200149258bb5018613e4a3a80e685c712c41a442c79d22)) (q (ReplayFast.packedGroup 6 0x2a44e142cb814a4c7a153c38123c90a6e06e9086850b000c3c7428398b20a0c1428df4851715ec88b420d80da469a0ddc20d037600a202ac3bf0aea0e8c84587fd00aa1e5a138c27105150a463b68bf285170fac6728f850e063f22138c6d30fc233947df87091f0d090646280ed01ea365a10ccef301ea36e20f4c003254624720e2c2db00b1053e2ca8738829b1bcc014413f80062b4209ac0031625042e291810b17e9047e291810b90320bba07dd5110cb2195c57d40ab80062d8a050c2cd170500de0018b468063000c5d1401980062472004c26f0766183c0188292800700dc08f80030032002441e826f07a206a41d99269216208fc15b934f0ace193c1e285870a5e168c3f588210912053a004c3c50b0e006405080fb02160064055800301f6159c1378009023e0f4409f83c50b0e0ecc09a8b6482170eec16540fb814200dc051c2df143902862b380190156000c1378009023e0f4409f83c50b0e4a4c1d9803714022e0c46e8b5101f612ec0f485a30c9e195432887e90fd61ef43e8876710422b0c5f581c5013e028c050829b00024d4c1258271029a15ac5ba854f0216519c5bc414f803202ac001929304de002408f83d1027e07341e2413f87662eac0a78367092632549e1411f878a000c00c83b3027e40843f5811f192d04fe2b380ab00064a4c01b89b90a3e280209ad021097653aa08fc5270789023e16a8b0a80f70b7c16a8b1480b30b7c5694037806e02aa02bc6d3054d00de01b80030032016402b8fd314d5015e01b83c50b0e000c00c805904de159425b85a30fd620849498a630912193c3ef82db146100de1f085670006006413783c5006e015c03d808f027e0a4425b82db11622af2047c3a5096a1c7432782db0fbe2aa203dd5230a5e524c16d80c708a22b1a01dc26f079a20fc11f803a80af00dc1df83c50b0e015c03d91b9027e1dcc90d82910ece208429084bb096e0f8a03dcb5512162d9202bc00300320edc0d3811f1fee0d9c0474037806e015c3168b7480af0f14001929316da2d4425b8134807709bc1e6883f205e086402b8241052900de0d283c5051612c40658661078652bc3f48037089e2db43168b54806f41242c387930a061c62001c07b000600ec527400380060f9401d89b90076006443385670a4e540c01b83430fd50f9600180190012219c01d82c914c618b42cc403b807600644338c5d1fba1fa461f43e3815600645cb8bad024e465c20394050f6228720a0c2d915c5042e2c485210992042c20e81410a110f867e98018878b219c00c43c1a7ea4d845a8427f819609fc9fa41b18362285a1dec2cd05b20b7453f43a99c8238fc27d8e38874f018c0b4437b8dce2d421a9cb2907822d4207dcb8307c22db202ac0550f3100de07d8587006d0d0e1b8925681f7298c3cf80fa837b0d9c1434125837a04920a9c36702a502d62ba80b486530f348c2401b875a006a177c56d09cd0b4e2b792fa83bb0efc0ee41b7876206da138c0b104e10afe3138890820f0e2408342a58712212a14fc9ed0cfa283a14ec2d30c82112a127c787149d08ee11d82851bed08ee3218f3084231cec0cf41f580d60bba0efc1571fd507761e28b2883933f749b08a0e837b06b42be855f08aa04920dace951f5e13f47cb41b18dce27d2066c8690c9900ae0918085033d0066066802b0362006403d81bd0ace033401b803b2a061fac3b38821057e07244d694ad07520ca499994f914b206d453041c9803201ec0de89b901560dc41d68019006e159ca8187eb088a40620d8c1bd036100ae01580aa819b006401b858700f606f406694950685033600c807b015600dc2c380cd037a07248ef856709f229d42d087eb104223e439741c9936621744d541bd8ace006401b81bd09f2251a0dec019291600ea0d8c01900f62902066c569035e006401b84f900f600ec0668a750476325a066c5690b0e123427c80cd2915066e2d28a6a82cb207c4148fdd0e86059202ac76700a905960e480559fba06940e581dd00a9023e00091c68033006404794b3015503463048afe811f02ac047811f03be0062066c527098902d61d5876710424e140d8408f82ca02d42b380ab019a023c29380d1015e0f240de829e811f02ac0668373016a159c14e8527011202bc8ff808f0c7e09ac136821103ea008413a819b049e12a20cdc0ab06e6022431f826b042209b40d0886d075a0f2417a92690336120c2548133018e12c4a57408f853a023c05a429da57a13ca047c58b011e2872127d523140102d605a841f02cb0a940b2858b082506f6107858282cb06f415240d181a21d1c29689d68033033467b80cd003205941278353053a02ac09389471742159c2c583e507860a2c4fc85f325761eb45b34353849e02ac066812702ca02d41a98371267a1b4c2b394f926a220a443889b086a726b495e8a5a849f02ac066812700320594127829d0156159c29380af17420ef2127c0cd02ca02d40558567146a26ac1b8824f0fd6198451c40cd853a033214fc29f07860a2c20d429f8a5a2b9a066c01902ca213200cc01919ee00640b280b5053a0332127c76710422fac127818d0da62322066c0ab024e159c1d3858b0b421fac41080cd12124afca7c922713ed03362c585a10fd620843b384d9015605cc44d89d30b9a385c7f483c315de1b4ca5483671191) (q (ReplayFast.packedGroup 6 0x32c25680f70ea21d4c7ee87670947194c916427f8b2616d42d8843526c907261df83c521162fe43cb8fdd26c22e2a05ac3c506a20fb444986e1039209fc1df908b17f21e645c780b5046909fe5b68b7529860d9c256827f16a1072650081c90f2e52d2250c57725a2121e2c9843b0862121a249ce031c0a13f46f04487883e145a23ec47d09260b34547447d89262aca23dcb23058a2aba22ed06d08b9080e1b3820288cf09bc43c430d875a0c32150c571054108761b3821c85df1aac1774353a9fa0d4a01bc389006d05962ba816488b70b2c4534459883e50120fbc1f708b50fa675e89151d850496266841521fe052c09241bb83761e2212cc26f075e0f241cf425191b227fa0dbc4590abd032606484671441032606480cb1525061e0018fd312de061c16c89a6830f000c7e9896f07d2219209fc47b20e104d609f8134809f19d40688def182606da024c5b721d900962168431294a00940248cdf0c5601cc3018001009e0244010818704a2391412c847d0e66414a12cc4d509ae08342554251809200940278187090e01cc0488258830f000c0f490c0830318ac039859320a5013e218842d29110096216802504a210c4250804f030e06041204187809e10b401282510862116c07a84a28303002c0b7404f894210b421884a903ee5224027800b030e060473644a9885a10c4a4480f5009f013c250c42d08625292027c02504a210c40b7804f0941128e0128251086236b2250c00b1b4106de0db8afe893311fc6d1449385b60b741628b2687ef248c4da4177833e05bc001411d87ee05dc08e4213832e084a0bfc17f14011236295835f031507de246818703ed05fe0868b7882ef05dc0bf817b1b3d12366e5817f1b491176827915905610986137866b04c2034c43a441d8d62469c2244411a34e4e5c829440b850a0b544ad43f99c0203cc7bb436187f20a5a1aec40b06c20d741ac897e881710744a94409920a03b40798dd4880b01c48d34327880a37ec2308dfc860f02643a54257864e4e1a125c4991dc90896053943e84470f0c891421382ea000a0adcdd71ba213f46ed406f84ae056c0a5845d20fe01bc10984a10041084e22e94a5012252220adc45d04ae41fc19a806f091a419c225815b059617ec204841111d61fe40b3909b29b6038a0adc33520fe1174224830704ae1434288844b00de12348338223081611f4249815b044a092c1094493866a01bc0b3909b01c50c1e0d490f319bd088e22e833500de088c18390f302ce005c249430788ba41fc12b848d066a01bc2519066844741fc22e825708960cd4037848d0446419c18384a38ff2128626d94a4860f094419a806f02ce426c07194db076e0c1c929907c892702f4a52448d88ba095c83f940c88bb064c8be907f0d7e114212bd04f20fe112419a819304ae509c22e448b875a1b52244c72100a1026e04d839e89070e4c9fd4481889e12b4237447f8a02432a059c0b3176511ce29f8a7a83c31704aa9414983c208a40a4446588ca196432b8a8288cb2e5c32f8a88836f09ec0db430d86de0c320d9c4df0365118e1b285ea88bf3ed422f8f8b0d463e0a22fcfb508be1a747c0445f8d323ed222dce851b8a05f47b6439987322e0a229cefd1b6e05f473d441f8a8a47da20ec35f11290ffe1ff8f6a83f30ecc0fc887288371bcc01484178b3e2b3a202cf5f1ee2118c6ff4179830e39da0bac90f02f205d40c18e7682f336c40bc8da08733114c59443878a8e3caa146c89321d90a161bd8b7e84ab143c2bf855e849b0e8c5c442358db215b440b421d85ca101493b41158296045494f420382a6471a0c2cddf1bfe061470541fb8cb2195c56c411d83f604740c381851b3507ee6d18e870306395a0dbcc13014a281a068c0d10cb2197c5cb41a18cb2275209fc6570cb228da09ac90314d103864ed865f140901ae0358c1a816704dc09c8a5480d701ac65881ab034e06b401094e901c2193c1cc8387185d02ae26086c680d70e1c1e483df01c2193c059839903560e1c1e4813f0312540414a80b710c6068443e806900d601b43a481fb0606038432780ab090206dc10186c70e42093409a42039236093456941b78aa61564848823f0a2e1bcc98440ab88fe0384055864f0aba152c24584bd026904fe0d681a901b2069ca748c1a826b06a420f841d18da106a087d32703420e641c380e10c9e4cda059c38707920dc41ef40ab821e2f9411a8bce806f0e5c000830c80630a3401883b107960a142cb81d3016606fc2a481b919ae06dc00193b90efa4b2c0558fd904aa4eb409f807910a20874101803680630a1414681b7082e04d43ca803084ab069c12a8097227d0a16398828d0509115631f826a87070e0c9d5445184ae48420d9d179206e1112001c0030365111600185348843000c4d2441f8006257220ec0031459106e0018aa4882f000c5ca41f39372285ca77893a82bf3d5c79a822b1f09008e15581f30e9a1144048841302be008a209c20f079a1dea1f5c2df14f90f966de88331e0507ce1d981f287c70244a2541f388a2024413781f304c20a5402080bc84c3193c33580e1007507cea2d8451041e09bc0488c0b289e4304a25826103e645dc2f8826887c339dc1a48e22878b164c27243438b1e04dc292892112261bf455d42ef8be245da165c7130e2a0822054c2cb1376) (ReplayFast.packedGroup 6 0xb040fa812506c20a6c1838a1f01422ab44e08a8125e60f021b0c36105be2a9c4e58a2f158a4fd43b9876710422b0c0848c0317ea133a1b0c14f02222ab44e08a2526b22a72092c1f5009e01f40f482db05ba0d840928a61169e4fd43b989ff10421d9c0a78111003215d41d58ac30212300c26792010c9e1c7a1b0c2d105b607d4027801900fa07a4160829b15f20c1e336836121c50a6e027829a83eb013c0f481f505b6170c162ca3104670b6c4e6822385b62af41d182db044507d6027807d03d2298c10f807d03d2280400c804f00fa07a41608b6d16ea029c06584ad095201dc1198dd903ea37e2160c4bd098604440a782a705b60b740928a6113fe2d3c5cb83c327ea448c3b983a10f72404c3278224854f2ad416f8b97154e272c5178ac507760f62132ce3909fa3842111d123158d087e55689c1144a2a7455583ab0445081e02c82db05ba2e0a02cc0591569045610382df05b60452103c125019604fe26b8a60824b2ab416e8b72822b2b140658a2e80fb00649498115009e04941ba807d058a00a203ec37526220f9c379859300fa434c09f86150112169c0ce93a701fa143c06e80450042522407385ab22b504fe1ba86f300fa434c8f84125822a049401494b327cd049600c81150bd24a4c370813f024a0dd410385c927be0c2c2d34207919641348f8413f815e26d41668082824b0dd403e8125119610cc87741258b92419c04485a70616099208ac115005204fc0928371043a4f141624125a52604fc160801920be15dc1d78115040e164c23884cd0296087c1ef838d071e0e442af8125060d087e00c8115027e081c87788cb099a11c42bb8191085a13ba09fc01906e2428a08ac01909124a4c10f8019058223ec8858a4b027e045482383710fe5045637985930aee43bc266811511d612f4323413fa63233fc48d8a98822b1bcc26690ef2486417c2bb85930abe40641c5838d07b60454183813f08f20a9a183c3af0c8e479c14a809518161272162d0111d8a1c0c77f421d80522fcc38187011df1081e05786f30052020c16e859e82830ecc10e40a185aa2a2a02dc27504de02ea028c6cf0ddd013e05080190912081c04480190142165402880af0d22013c02d82c905b62a3426190e5129211ea02dc04f165200640f482c513821654050868d15560eac0d18051015e2ab42c6844f098600642ca8051015e013c872850708f5014600c859501421a34103869103d2013c0d492c302a2335c9628381071a0e449f7946107c605042658307290a130c0fe805105324f9c35b805b08fa0b1455a447d96422c7c2568f7480b7028400c8207258a0184027830700a207a42ca868d07c64b0c1c6838119ae521414c86b70d2205440fe916d090e130c3d082c905b6128402d447b88f60b2416d8a94860f0224103c30706e6028400c86910b2a07a4027868d08fa1c84a42820707664b0c0a892c5071a529c9f7942a88fb006402880a0860f006405090a3206a1a4402782068207040c6d841418aee133493283070abd0286027814111be0282205c9ff077b0b344f040a181422ca20a7c61308f90506027814f11c605045a442c1877a0b0457082d115310b0616082c51511053e0278ba7029e2a6c16e8b48829f0b141668ad2809f00641e892c3009e138c5d3869109c202bc3798029050a0b7c041c6e716c9013e0a784e317de16540f484e108160dd404184e50422013a205c3d125861a44205411182220b6c16e82d115ed044608882d905be2a02088c1111565138e1e892c30d2212ac1e8901889c30f4400c86912586138427190a3115630d405780290b3e0b444ad44e389c200641e892c30d2212aa270c01907a24b0c34881a90bd21f9c205c6f3081600a226bc2dd1449133e26782df05b62b22267cb7705ba2aba265c0890145131606e80db00d2548225fc47f00510ffe086811e840b08141ff8f610a0a3dfa1ffc4fd07fd12ee3b98fdd24ae1e5c2ee44b79b5a3afc0be8e70896b4fb49ca411d823a2f5422544b18a561972250ca91095a2a4a08fc11f249d0fd6153905885ff1b2c47740a386e2028a0fec51b086a0a320e4c1bb015d07162da9241087615348d24193886a10c48de40a387ea031c05181e90032064c0ca8351016a130c20f94a1065e07142508275234a0d9c25885490af207240fe86d327ce0bcc17f8029051a0e7c14281b10772204a258c019018e0d9c1f684ab8de6106c01482db0509071600c81930862121c05781c50375128605183f5293107264d98a5d0392294a1fac0c70032064c0ca85950d22074c1e88c8d0ce6151410390eb090e4f9c0fe884316f1081e37989b500520b2414241fd840e138a063c0c70032064c392827e83930eec1d184f10f3220845fc879c818f00640c980af038a06ec21a90de816b06b40d5832e814707a400c819306a201dc05a80af0b1e028c261841f29420cbc0e482c9077e52d43cb87991fba1d9c9b0914f018e283c1c38bf903fa2fac327809f18a60fd459841c98986280455a8b7509520b445b68af9016219b462940a383d2072450081e9014607260e4835121161e5c7ee936105be2e920e4cb83016a02bc0c98ab5039206ec01484370c623be427f8e78839302d40e2c3670de502d60f48019032606541a88077094202d40e481c5140107261e2807703922db45ba84a9814e))))) (q (q (q (ReplayFast.packedGroup 6 0x43320d0c031002500362bd8391071200347e741599816513c0b44145a636175209fc49b092e387a070c42b209e0d1a026c593228601343c2409b8136157a06ac44b120205da041c083176502de07089dd0cb60682058c3c904de0ebc8678c3300d616b2055c0d5134e02c44a680b70156262c001883d0a15035605582df131502de0558886816302ac4c58539015602c44b7898b000619b405b897d04de099c49d83b31faa07c42a088d0816f02ac38740b181560b544c540ab884202dc4d38721016225f4055896f10de0af44b040b7816225f405582c312dd02c6055896f133210840c3893b0aea04fc4a6859105b24abc06589a70eca1c847ee81cb038e0514099884505a22582055c0ab02b202c2055c99901aa25342c8897d02b2000c21083af030e24ec9ab87730ece2fac04f829904e602dc26087212a56446c0554159800619b44d386a10c9e04fc4a68421030e24ec999881f1fba26642c880cb03961d240a2413f8842000c2ca84e481ab108400184af016f1a844d340b1800610840c3893b075e40e44759021016e02c43b98749027e25340d48cef2a42096c06a82591a7a407209fc145245a2662088c38122810416261801881a704149d740a9879a09bc9c1406180c20b5416d8a8a80c32ad41688af88027002400980190152034c16880610f864f3c4ee406181a60b6c00c80a1001206a4167811100c204fa088c013279e02a6050804f0006088c054895505aa20f44a740a98142013c111800305b60b4441e89648027006405080090352044400984cf00c302a47fb401380124b2c00480a10222034c2bb859505ba0b6c0d480af036a16340098061034615d40ac80ff172e029c70b844f10621d943b5876f0f26193c3dd882b098e23ac2408fe90abe0fec369951282b315d40d185770b2a06a425e8b971c2e113c3b28793098e191c4758ff68027165400981cf02b102a61e783890e2602a20acc1a902b23fdc0fc82a4839f09bc1e781a90fde0ecc9348260836b0b6c5ba411181a60b4416d8111109e2bca08ac37d207a0892069cab505aa0b7c050800915a60f3c0d48a8b04de3fdc1d992690153098447540a1918e200a01dc3b3216200ea030c111059e04fa004c0610032130c0a7811104de0024050859503ad028603f837700c2006403f84c3001204541ae8e1a801301fc1bb80610032130c0a7811100fe12f400181b501420354069800910c602a486041b580c20064261814f022209bc03f84bd00060b3c94c909b27b64f6425b807f06b9028603080a1003104fe4e082dd13fd02a601f816e80c3006403f81e701520184697813e80c301fc1bb8060824b099471f4121824203b40da82c709fe13ec745412186b2048427f85051c7504865f08e0e80c3079c03080a9015e01fc1ae81f48153079c03f859303ee02a48b3835d081234bc03188f100ce146c092825f27ce04847ba40a9840e07dc2c981e700fe0d74108808b1a5e51cc27b81cf007a0e1413792b52a164e4c0928f5d1d423db479c8e6b1bfa08a426f80a90502300c542421180c2018c10d806704bd073e10381e700fe022c01e92b52726073c15a82b307a251da0e7c07f03ce34bc0fb835d039e0abc20441cf83ce081c03f808b007a4ad49c981f728e6084421b86691a5e0d749ca84b5230e073c35685b4839f00f40e78283052e02a41938a82842300f495a93930b261afc12f93a107a20acc35885b4840f164c0f3807f0222053c1378211040e022c69794730d7e0a4c3c191bb07020aca103c111029e09bc03081d7022a081a108c26f2286109c2128d2f28e60a4c14b838120d640ba0fbc07f06ed079e03f81e706ee522410881f702de002ca5241e783ce164c03f80030d1a088a0f3c07f06ee079a111c22305b60b744c441e7842202bc03f835d03cd088e386895e840f01fc1bb835d024a38ba0fac6f3053638dc0768f7683cf1bcc14d8f76827f01fc1ae8377015e1bcc14d83f8824b01fc1ae83770446084203fc12500fe07d400c86f30b2604fc027838c827f1bcc030806900da14f412f412580fe00640f4804f014312f443d82c080ff07d400c81e9009e028404f807f097a130c153813f022a0b6c16e8b7313fe2d3c1b0859127ea15cc3bb8a4b17bd01fe03f8019009e52640fa81e906a61bcc1e2823310b2087a03fc1f500321bcc1e281f5291201fc37981e7056a021405081e900b64fcc1dc804f024a0b1410f41e7a0d208f2092d48903ea028c092807f0c424fc48a281e71d7a08c47a441f5803212ac0fa84c3040d07d600c83c50b2607d4a44841f014614540f3843720ed07d60fa804f00d20e3685d80a086b338f472584fd1c2907d600c81f509860d6414680ae86b313e4255429b8b3e0b6c1bd4211a9460a6c253821129110a6e07a835d1b59088e0768223071a129c6f34223814203b470d807f009e42ea0f3c29b0006129c0f3822303d203b470d83e31bcd088ea4482111bcd079e14d800303ce0b6c1ac8b5083cf013c0f48a2303ce07a4027821f07ae088a14dc17306ba0a6c0b984a71bce03b41c6c8631c350d865cb82dd15550c1e75e829b81ea36b20ebc3d127ee075a09fc13f05be0b6c51741f583ea0b6c16e807d170507d603e8058824b0494076804f014201fc85d80a31c461c2470d412581463bac3848ebc8143013c00c807d03d2) (ReplayFast.packedGroup 6 0xa5c00e8c2915fd048e091843d032a010ca52412383f60d4c28a819111f6091c0fd83530a2a2f5c30d8123032200fc37886cf03be110c051831306220ecc09e41df86e646b41a6412383f6048c1a98517031e110c0cac5f5009106460ab83530721052e2598b96817b08943db87bf1fba1dbc251409d8776191204bc4cd071d0096135802504d900fe08380970322041c1408027032a0e74123809705fa1adc22185f1053a077c5de867505de078c0ce803f013a4074130409d888606740a5903503be0d2c82680dd013a307c3e0403f801600fc14780bd274e5374967904c832b0a04123809705fa112c0ca818f03ee0a3204bc2070bf2025c2658281004e091c1ba82b922010dd61038107048e025c2658c7b0502009c8808bbd03e206fc03f4207812e132c0cc8281004e091c103810706ea0e7635b8853011246c21bac4410a2609c204bc097048e494ca524097833e041c140802708961adc429809683230a0412384cb03220a3429e82fd012e112a17ec0470909025e64386b706ea0982046c36706a60dcc0c881fb0a2e109c089830102460bf40ca828d0a7a0b1437888fb0092112c643808c8127529406080931fa90236140854b03c6025c04680c12949025e93480970126038a0fcc2b503f60fda00cc1f90031079e0f38018809b013400c427f84fe00621cdc4870031064e0c98018838b071400c4397a83200620fec1fd00310e56244801887231e1400c438fa34a00621c6c4c500310e1e23480188303060400c438188b200621bec3c500310dae8d1801886c311b400c41e383c60062146c28d00310d663e180188093012400c4353883e00621a5c38700310c9e920801886471d7c00c428b85160062190c67300310c7e1f68018862b1a3400c42e18eb20062168c66700310b3e2ad8018858f11c400c42c589ca0062161c8c100310b064658018855b0ab400c42bf9886006215ec75b00310abe45d8018854f542400c429ba48a006214ad52100310a4ea9b8018850733bc00c4281a1da006213dc321003109ce191801884d3427c00c4265a4860062130d0df00310976851801884b740ac00c4247a1de0062121d0e9003108f62db8018846f438c00c4233a1860062116d0e5003107ee2c9801883eb15dc00c41db8b2a00620dfc7210031060e25e8018820f16d400c40f98b660062056c5b10031017e2d7801880a716ac00c404b8b520062016c57b0031009e2bc80188037456482782b4801b1f9400c4001803215241c884bd020a006c0df8fcf007e012c00092890cea427c00680df063e009c0168bcb183a32ec2288eb303f61712013c0192546006a006c391020a1c541cd871305620adc812884880030064025854900363f3c0df803f020a12f4056800d0002009c47594690161000600c85490aa216c40828725003215242a8839d0aae006c7e781bf007e02b40068105009612f4000839b052a1fc4323925306de006406e92a3000609ec08380c918722264616805f1879012e1c8801b246a009e00c85510a9216c40828724803700642a885490b62041438a8713004e05cc392804b087e079421c843301f2006c2a885571496145405781db030607d420b8d6f115e353c69c852300a616e20fac243046e22d445986f7116d060e68a8d1109f6347a07cc10501f1012e00c85510a9216c40828725097a012c0fa8077030622fc5e141f58032012c2a885490b62041439284bd030607d421d82331ace08cc68b87130aa20e441cb85570e121c0c6bb8d791e7608b2119c391072e1ed4aa4880f045b08b41a2818f006d08b69f38127276507d645f8be304ba2f9a0c1c1f500f9012e00c85510a9216c4082843501f20674215804a81f30dc43924027820a009c00c85510a921fec2d84027803215442ab85490b62009c21d843f097a0414000839701f2509c0c1831527661c945de85c9091632ec47e846527263a6a0c1c30509da4f7207cc36f0e49009e00c84bd0006060c6258cb3179620bc07c817d060a31bc6618027048e08b465b907f1939009e41785ed004e07b43bf87a92242329421c8705196d060e6598183179508c675f8e7109fa3aea102c0af02d61bcc102420d85660834158421182f20842114c6fb0031088e1f7826884370414a4442119b4230ac25b41b5831e50920c3c52b1ced03a600c802d805a07a40c3402d8af6088c1e283ed0b26086c03c81730646491403b8031034e03a40168179114a418c2009417036a14c456540e982e601dc26682110c8e10040be80e920c6003c20a941711d60952016c2230af6164c2d883db078a0fb410d8323248a00fc03b83b10062069c18282f1045200b4850846718660e7c85785570a2900b603b80dd080200b4476422991f60afc16586f10d9a06da111c21b006202bc191817302d61bcc014847f01d2024406c806d037503a60748e0c84370d8c61b42118122036400587a282f714ac05740f981f232820bcc077096e05ec0bc42078bf60b820fcc4d50f09079e0ab810503ce0d2c36081f7a2c21fca0f3c15706961bb41ca869103ce1a4c2df904701ba04ac71841e78b2613342bb86490d25075e0eb81e703ea1c940ab819d03fa02248e2881a83eb0dac39241e78e46075e00c815704fe0d9c0ce41cf835a06ac01041cb9d1e13fc7d341b7813606da0dac3ad06de3f640f894dd177a)) (q (ReplayFast.packedGroup 6 0x8c427f843708620362072c4b701ca10d41188397015d0396123817a81b31f7401440b586fa05ea000c3890001024e82c82b7259e0e1405f81b8811b3f743034089801202aa02bc009062a000a02ac9f113f2235c50440478302414c038834e807f038c218803f092603b40ad403f81ca03cc09240258bde40ec0f74009872a013c0048a63004a00241ca803f008e07a4a618b6d17d61d943b78fdd1056470c8dc8b2916a217947f48af90da60502023c009072a07a45004025872a0094004804703ba0f0c5a8920900c219b447581bc808f013c1ca8a62804b0024027839514c600943b28fdd00120e549168b74804b00241ca81e9004a458c5004025809e0e545318027072a00fc0f48105034a163c5008b7515f248b4336877317d6027c99f849116f21134332400980aa002401283670119009608280890c7e011c1b68025089500261ca80090c7e0224023810500ad01560828055011218fc023805788960dcc012405585b6013c5188395007e07a416d807f00c21364164810502e6163c4e6805706a2015202bc3bf09b20e8c54d826f01fe05940e88fe90766015a046c395007e0b2416d806100122a6c565810b021200dc143403f807e02ba023c10501120fc201fc105048e0df4046803f033e0674042851301b2112c02385ff04e102162248443008e065201fc10506a6021401f84190722055c0aa80930169023608284cb02a2065c046810682a30df408282470996036422584490a26054426d85ff0dfd0546265810506fa091c06c844b0892144c0a886ff0bfe51dc07140d9820a03620dad1f903d906ce37986210dde1b3c1a2418f805a0c7a0a5c4ad0295020e041802882bf057c25684b91749057e5cb84b31715054e45180bf04b505160fa811b04ed04f6082810682770a7c50e4123955a289c4618ac0803b123c00e411387461ff2066c1bf020d032639282bc816b07ec02f8353088208f447d8514814723941c8403f811200fa026c56d0e2d00fe10f80b5009a03243178441084a07ec02f8549069600fc1b581b50146044c75e83e91d861184066411382261c2c77541138c5e110421281fb00be15241a5803f06d606d43858efb08c21a8c066cb97014608743f98513208e45140cc8601061203340f340c9809a087c0518eb90e163b3a026c21f009a032476840cd8146066417181532389032605a835303f6033421b80c90a29033621b81fb016a0d4c10f81b50146145428b8bd7040d01360fd80b5043e0d4c0da80a3009a10dc28a851717ae063c18980c98bee044c1ca878a809b013406480a3019a0c2c3f940cd8146097463d80088193013422081fb00be152c2a48107014603349b781990a260324138860105ee04f47f38ff481930374712888301910336026830b01461fca026c1fb00be152c2a480a3019a013463d81d704c205141848152809b00fc0d980cd08820d2c1b58353036a028c27c8173009a048c28981f702be04ec26e84450fae411420183fd006a3cca09dc34b06d60d4c02681f71ef23cbc7a6822b027507de7d98f6f111e3d1c749831b154e195c54f415f83ee04ec0af82391e3a3a04230831b172e12cc5a941f79f023e1423090dd08be2e5a0afc13b045608e40af846121ba2e5c34c8f54827704ec5cb84b3156d048e1a9804d007e06cc0fd805f014613e40b98893031e048c1008e6109be07da100cf791e5e3d347df8fbb04560c7433841f78066100c3d387ab0fb21cf42228f791e5e3d341158c16836717bc2f38f3282473dbc7d4888f1e8e3edc737831d09be2a8a066ceed01460974220842503f6017c2a4834b007e0dac1a981e3036a048c0c781fd03661bac0f391c5019a18141848202819b082411f80cc83cf1f3c10181e68367028c0da93e70fe5048e0518c7b26de0134091813b88c23c12091c669024502d621a843f016a3b840b984f90146087c0c7813b0e163b7a09dcf5b1ec23d8c0d98e68816b10fc21a80a3033202d4185813b1ec208947b1413b83ee09b47cd40b5887e10d40518f23043e097c05a85bd086a146c08281b5014609e409d8f611e6e08bc3828f6922c23d948a28f370c1a3a0c2ed8319062e409434791711ecd02d621a8019065e0e442ab827f0a36028c0cc810503f60b1421f80b505c6471413a833d0612181433a88b90e4904ee21a820102761c2c7a2413b886a006419783910aae146c0518199016a0b8c8e2834104ea04ec0fb4201848a176c21a851b020a087c0da82010c1a09ac38583191d1a0c5c81281f70d1e3e7c8b087ff22ba3e7213cc435087e3b8212fc4350722134c10f843f036a028c12f8f9b1ec61b7c136c7091f4909ae1c884d30a36407c122870b1f3e09ac55387070d2e3e848b08f9c84d70dfc746425f886a0e44269821f036a028c36f81f7044a3d820fbc70b03ed06d60fd8247099a06d41c7421f843e10ec123421f807a087c3018293009108963828f68843f07ec05182c507362184103c18f062507de3838fa083bf1aa43538fba812b02ec060809506d506460fd825e8247087c54f809d1571044e13080d9824610dc21380930226065c0a880d92911024e08386b10c7607ec1628123086e187401f81e304f208240c8808d032e144c331830301250646091861d0c7600fc08386b104f2082421b81fb058a078c0cf819d0a26198c1858092803b) (ReplayFast.packedGroup 6 0xad4203815f02560492023c02b00a210bc02340518a861534276830509dd011e0fd81c8805707ec0ed816b06920cc41968335067200ac023805100b6012c22185f500c201b631f801a80c3011c0fd80af02be0ea403080eb056901860ed812a80b707ec0ed802b02d60cc41968339008e07ec07680ae80a3076c0fd816b06620cb419c802b0452011e0fd861d008d00ae015840700a100ae0ed81fb06920fcc2a1802b00961124038890d1c66005c0a9815901c500ae015805183f6076c2a1854d09de0594223402b83b607ec0b58339015e03b42168106804339fc09384fd033a3f1a007c1f5005607ec26682470002014402d806100da157c1be8021001e095420a402181fa418c0108099050501b61be81d080c3014402d8247020a07ec13284cd012e0a9c36e8061035a06ac2ae8021082a45142e382a905860742030c001075a07d42af847702ee0f6c17981b680b704bc207809680a3091c00084cd03f60eb40fa8363078e0b94028815d019e04bc0bb4051835a026a01fc02b007e0144057819f00b60d8c108405b833e0a540a6847f1b4201e40bc836f082d014601f8049848e000416383970c4e13340fd919f075a07d4213837d085a084c157812f228a0be401083c7035a06da01fc1f5007e0e5c21a8280807f06fc67b80af01ca007c01481bb010606c4a168959086a03fa01dc3ad122d006e1ca801b02790076a1383a68037007400d8105001200ec024803f03f60df4123805701aa04743f9403f809200ec009801d020a014401f844880a301240048013012a0882024c03b0012004ca138049074e01440098009284e01241d380af00760d7437984bf1ce101460508009079a481460293c322aa1b2c06140498012509c01d801b003a07ec0f3805727ba439c03181b9009100ee01d80a100120ddc1e6810500c209bc33687ef021e32ac9c18bc88077014400483770142062401d8ff7000e005c15240518012006c0098105018201cc00d80c1020a421a01dc0a1001200ec1bb4049803a041400491750891007609e80a1003a0f44358804900ea450c817800906ba0ddc02d8c1906fa014200ec13d0d6e012402d806d085e18ec0509477217648040ff801c80eb012402d92cb1831016e02484370435007608286b70039012600d8009002618ec05a80a1020a041c358807501164fb4a3b909b0886012402d887d079a07aa045c5d1027e092c71340758026041408386b70d62028403a83f500c101d6082800900e74fb4a524051803603040828de6807f02841e68009209e00fc1a484050576038201fd04f01420f344458e350c4e014200dc02d00360c7c054401b814200b401f801b00ea0c7c8279055234e0ca200dc075007e0284038842900e6109c00d80a9079a06cc4454075807e07b401680a100120ddc1e6807500e6109c233820c80eb00241bb83b5014200fc0f681a1005a0c7c1e681d7005a0d241f981691c660cd41588017038209bc05f403f827a063c05781ed03420284082808b03d6110c22483cd0d6207bc01f88a90126085c03a945928da485201fd477008600fa049c0a1034207b40c781eb079a041404584490d62110c45481190126426c0ee921482330284105811904ea21f490a41ef80120d241f982891c66024a054c0af001207b400181a106ee0d740b585011ce1022e0d0800927da063c05081eb079a022c35882b7193e0e149d6408b8342063c0f5800927da07b401680a1020a1afc908808b001e044405492dc83d700240f541ed8142099c0304095815e002404a841a83d70ddc1ae82048143041406680a083cf07d42668262812b0ddc1ae86f302d601e404a41dd808611d20b8c08701020082086c58f026e14ac086856f06860de40b886790dfa095a0ebc3cd20a6415422e83930d15072e05a8ba48247048c4ab41b988560872041c6f3010503ae06f9027079a03aa0dac5e30369069621a8106833f01f4055419d8a0a13ec74c419983d63fdc94841979b52356a0cac1fb06c105c631982d282cb01c471940b3826e04e452882df0165056e268838e82af298c085c10b02120a2a0aac07d0a5602aa04ac4991b8d01060c1823700820252035c06b04de0ebc195836f256d048600680af074e04820a8c10502a22e5c7fc8afa82a30414a168bac818f031c004807d0e49051605781419e063ba427e8e7e824f072c7d140c7820e01f400480c7087e4c2a02fc15f004e017a072c7310de501fe5098bad285a2e3a03ec73100f900ae09394b301ca050403f83710fee00ac0a8843b028a025c0ab950702a9055e1b883ad119e05569e0817082a301fc1b8802b0fee0eb409380e5028252cc0fa82330502054446793b502e1054603f950700f9050610984cb033103ce429845b0ce901fea59807f024e00241b38725038a1fda076c02918a23c0a072c1830701036606c873116b5036627c83190ced02d609e80b5037e002406c80e5016a002405580ed020a076c11640ed973e0e945cd809d07fe2d6c1ac8a0e816b03940828009048e02ac5cd835f013a02d49658b5a81cb06fc5ba40d9973e2dd44cc88c314e502d65cd824914e5017607280b5096e05cc873853100ba13e4118843501b1017673880ed087e10ec21a8ec11d723aec2f0805d0c16108c3d79045080600d43f9830b1d3903b60578281005a04c46f340d99ce2))) (q (q (ReplayFast.packedGroup 6 0xcc082835f0096009c75f806d052201743f985131141012e0828281006702bc025802b0066230c53b8a13070e023a019c003015e1324295835f0096006c113810500121a541d28bf50db2230c11a94970c2e047c40f88250dca0ee40198fdd0ec21cfc388805103a604cc0c581b500ee03d410c830706063a82028c3d502ae07ca025c0030056015c1af801b0096011e057852b008d012e00183150056015c1af83212596012c2988a77077e2fe45c7404b8036011e1b28ebe805700a401589f50006015c1908029279e2d72015c003020a08b4014818f015e042c5ae4029820a033418c8807031e000c082824700520d541dd8009062a12545fc8645142500a600480ab000600ac014832116f100ae0828319050a091c5bc86d9048e0a04016817f262e2802014c53109b20c6401493e70dc5008616f83bc800707ec05780470042000c0cf81db14fa04dc02581cb019600aa023c047019a000a025c1550005011e01081cb0006067c0ed810514fa04dc065852b0057000c03e81fb03b60f82010c1fb0006008406c8b9e804307ec0158021029900ae001819f0056012ca2087770eaa0b74001802b00a2012c0cf94410ee61d9c02380ef17d5012e0fd80ae808f0144025802b019612cc0fd80f7013e02bc00183af019607ec0cf94410ee61d9c023841715860424235800300b2067a023c003033e0f1c023805986a251fa028c00300960ebc01580cb096607ec0cf80af28821ddc3aa82dd00a209cc0748bc480a3000c0fd81b1139a0f1c1b48046809707ec16c802112b500ae015800303b60ebc1d886e88057076c0fd800314f61b9c52b83c70056011e1ef800280570da416e8a3080431cc4001c02b0042000c00481db14f900ae16f81db14c600860108003001200ac46d802105be00ae0ed812b0006002406f80dd00b5008600181e9001200845d28b83143a4d8416a84bb162900860fd8003015e154416f82d915f206f40e64003800607ec0ed80510036016401580dd069200841e6804b041e06ca015c1fb015e02ac02880b50a56011c03680cb020a04dc001802b1c26394471f842b108d00ae0158051016a011c0fd80cb0006441c8b5806d1ca100ae02880b50156011c0fd80af005651043ba87d50eee1d040658059003604dc00181db0b0a0084025820f286e044433d868519f61b840f082ff067e1294800831116da2de413e822880570164028801b008e02ac0fd80af026e000ca7787750ec20d7c246802b00ee083c22a4059808e02ac0fd80af026e000c0ed806080a3011c05581fb015e04dc00181db00b20144030c16b0de601841af8e7080c32d441bd885480b302ac00181db01ba037c095805900b70e64713405986be00aa028c05101560d7c2a9855117063fdc030405183f6016c02c80512152516c03d8b8300c30b6457c405b815607ec0bd405990ae01460fd80af008e02ac09b805900f2065c0c580cb0eba172c5ba4047800607ec05781db14c602ac1af802b008e0fac1e681fb03b6041400d8021041e1a1c02581b3223e0d24088824104fa49da025c01b041e0f340fd81db25520d1c1a4833a808f02ac0ed81fb02d61bcc52b813910bd00ae0ed80dd0256386a010c01b03f6076c95583250692120a001c02103b600ac53b800303f602bc4dc8a6301560e8c1ff402b83b6000c010835103f602bc05581370056284c50081f318121dd44fa876106ca12c44e6402b83f602bc09b8585021a044c5bc4003804200ac0018105003618fc023804b0d5a006c05a8105011606041b281f8809700ac08280210006006c31f8769008f076c2a1882324a6506a015c2610096011c1b2802a808f154c2a8837705160ed413d8261030606640a7402b83f602bc0ed816b1cfe02cc05540038006076c0fd816b066a0d24015836505160c0400e814914621e94091402b800607ec0ed816b0096016c130400380061c940558021003607ec057802b026e061a015c1db14ee149473b83650a01000e15f800303f602bc015804b07ca06940a0402b8056006c0af87251ded00ae1b2802b000607ec05781db0a9a1bcc14583b5060a0bc408b830104f64c24280804703f61bcc0ed854d1cfe1c9431f86c10822048420e404783b6154c040941720fa0f4c8c081e5044500ae0ed854301ba51dc41180910dea054c1db830120f9008667b80470056008400d805103f60204208854f181a02bc03090d7037501860fd81db0692056484340518042011c05a802b03f6076c2a68051069209f41c78431020e1ab404540518042011c05a802b0a86153447a845103f602bc0ed81070d5a01440dd808b0de60ccca0580dc80a3150c2a684312356064a023c261005700840fd81db009610d40e2827d03f60512010c04700a2008401581fb03b611242258407081a084c01484eb00e2018406e915905e21a2a030c02903f602bc0ed80610256388c27f8e0c80e30d440fd81db12b20a1467b85c317f206c2030c1810a9a405c2e9823f04c10146010802b03f61bcc023844b080e014402dc36500350146001815f1dd639d40be8dae808f012c015818307ca000a010c02b03f6150c2a680470866008479288368043012c0fd8021015d011e0fd80471832110c015806d03f602bc203815f0e4a0752023c02b03f602bc0ed85430a9a011c3798f25066e13b4036842f2152) (ReplayFast.packedGroup 6 0xac00b881100ca4c32006c029004229dc009800d0536009416e8029004228c200bc85b00550036014802114ee14c40b980130bbe00e427b93d92422019c408802b0a360df40c880d50146006c06c80df273e03247234009802605cc0068009002e000c00f85df0072484440893e6803f05cc00480170006003400990470c02122c9f340178052002400686cb0042004c0b9836f003e1b7401b803d002e046c1738357289603b4050802e807b13340fa8081010e073c0b8803d04120b2c049403d884a1bb40b38396806f04b414d401f8026003482388fb0d0600a40069047004245845eb85bf0b9202a453b8531273e0092004c029003e004c00686f3078e1b2c010817305ca1b741b1915510220e9c00e827d002e06ac268815b06ae0a6c07680370012010c017c18d01c6061200fc013001a1bcc365801f22aa204200fc013001a0eb437986cb00420cfc13e8339268d0036010801302e6003401583c7003e0e9c00e827d03560bac1b48347042a00bc245401f80260084006801f0055003600682c1086a01b2006c03303fa00a400983ad004229dc298817321e64ebc03180d320ca418c9d08017001a0a6c1b780ed1fc202ec21a8437004a4d1c3c080cf03bd00ce3988012805705340148472804b00a401093cf0111008602e8013079600847ec80130796031c14a81730006177ca39848b28e9008601090db00250086009828300620f8c0b982950bbe4f641e580c728e600f40108025004f004c01880b7006603e2012c0a1004e3bec7698ea51bde14c40528024804f004c050803113ba284c298823a8043001c009828310a20e32009c01300b601c2009c02900260084011c2df0129008601f80138026008405080d100b63c42010c0210306016c1684021802600ac4ee802105ae011a010c02b05aa023a009c013004e060c02d807a802700ac030802100260b7c04b4013813a0b7c00980a70046026a010c02b00c205cc04789fb13ee195c36c804d104e1eec16e89c10042118c02a83bd00e60a82010c08f05ba270409882ab0041011e0158a00807f00a453140358052020c06f8452806714c4308402b80560b7c015942d16da4f3c01a8b78805702d401580ad049a249c16d8133077601d404d841300a100ae05a835f074606bc02c807d05922fe41dc83bb05aa00ac13480330096024404c811504de193c9a74033816a0d7c02c807d17f20ee401583230026058c023402b812a00a6077803f00be01f42278105006600ac0d78591279e00a403f405f807e00cc0158035279e02b201fc0ef096600cc0b980cb038600fc0c1837d1c4202bc1a488d2807f022c0158077006605cc0d7808d092a03bc01981730056032c2c8803f0266071c3b982cf015e14ac02f408d80b6022e015803305be01dc04693cf011601c45b4408d805603bc03b81c31ff2022c57f80b101ba2cc40418142811703bc259803302e6032c0e1808b1cfe060c0ca83491c85022e0198137032a02ba019c03305be067c02d802b01de00cc1df83a322460afc03e40338066067c05a4033833e016c0558077057e00ca03bc02b01de02f434d802b01de032c2c88809094a0de42ec87c6805700ac045802b05be280416e89cd272200ac07780cb0386037404180e11c4d017e07780cb03860f82015c05f03d202ac01580ef00b6023416e82df156a03cc0598af9055601dc04f8b6d00460a8495083c0816702cc07740f381de070c06e808302862ca2059c795057e2db2046c0ef016a02349b0402b81de032c07482730056027c07b87510ea63f743dc908100ba00b405982a1166103be0e580ef05b22c12077c0ef039603cc1668b3a81e7069c13780f3053609cc1e48fd30252045c17a913901f621f2079c2df16e903be507805d01dd02c60e8826f079222f405880fb02c103be0e5942d171503b60f8830c814f03bc16f80ec8127115c04940298ae6029c0d18e170eca1dac3b787930f7620ac263846f1fd20fec36980288007000c0f34009801203ca03fc00900fd0416004814a81ff00240af40fb801251a207cc00901f503d6001942481df002420540ed80120942075c003036d02de00480b681c7002409a40e1801204ea06fc009049d034600480d081b3002442940d580061e32067c00910fd033600182e0819300242e240c780064ee2061c003111902fe001934a8173000c28c40b580122e0a059c009169102b60048bac8153002434440a1801219d204dc00916c902660048b1a812f00245084095801229f2049c0030abd02460048aea811f00244ff408b80122872044c009136d020e00480de80fb00245cb407b800603e203cc003015901de05c82aa80bf002400184a700bd00b60168467034e0a6c1d883c9227e0f7a03ac00911bd01ce04f82aa80e3000c193406d800608b2030c0090191017600182c480b7002439240598006090a021c0030086323a01ac18301fd009601a80248037006c5254057818e4f72028c01b15a5012e05a8b58806701f45b6402b800232b2014c1f509d900260018105045a00ac1ca802916a20224004802b072a00cc057804b06b2298a025cb790ada1b641458109023e0de44894033820a078c004c02b072a00244c5802b072a28040158395006605fc0198ac30ede20ac0158395249a2de2019c003064100ae00183210006015c00d802b06ca)) (q (ReplayFast.packedGroup 4 0xc0b9800b06fa003453b81310a62040a006c0030026003c024400b8026001c398802a801300a40038013000603a40968a770a622f8c0148007025a29dc298800308020024009800704e6000c005802d0069002600380130e620df4015400780260a540b980fd050601a40068013075a0a541418069055a0f2c01881a90012000c0b9800f06fa03144808007008a036c4288011002e02140508c2913ba4f3c0a84017800610cca52401186fa111c22585130a1a014c00080eb05e20be4138400d8e6205b2004c0cd00e2004c1d68173002200240068ff3176e418a006c1730022004c1d68363237e418a004c3e5000700a4009801d003600840068a770a62000c040836f001209cc08b837d0d06051c07180a114ae0d6c7bd40098026000c1b783ad003a006c0068087001205cc02b80c502020b9c00c801701ea02e46a9830f084a10c421b8f7501fe1bc40678040803b00a4010800d14ee000c0098009053600941d6803b0e6e0dbc18985cf07160ba40f881d904a609c416c82cd203e0acc519401b8042000c009800900360eb439b802a8037004c0108003001209f400d83ad002e00aa00dc00306de004a006c00d00d9005e17282a31021003621f80090006004c010843b055e00ac1b480e504e1000e0098009004205cc0068003003a) (q (ReplayFast.packedGroup 3 0x39c06b82ed04b100260148013000e0a6c002805d0335001602e8013075a00240008007000a000c0ba800b001a003c0138910801f004c14181a90066001c14d81730532127c1c980f0801b004c00580090796000414181a90006001c0ba816f006605cc05080d901f60034078839305f60e0a006c06b0029002e004800100260f2c14181a90006001c0b7829b018202fc12c849f01b203ec1b788808013004c1e582830006001c0ba816f0536529403780c1017e40bc07d849e800b004c001800702ea05bc0fa806d00f20f7400081f500260f2c06381a90066000c0b9800f000a030c9259255113d001e0148009000e) (ReplayFast.packedGroup 1 0x804f000600a453180290045000600080aa8007067c000c013000e0a6c0198173000a000c0ba805d11c20744a5280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31225 : (runProg 6 (evenMask 217) (s31225,get4 s31225 0) p31225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h62 h63 h64 h80 h88 h90 h100 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z5147 u63 63) u127 127),Z936,Z936⟩,⟨(R Z1735 u36 36),Z6060,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2557 113),Z6990,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u100 Z177 100),Z4258,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 Z1107 24),Z5316,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1963,Z6260,Z1963,Z1963⟩,⟨(R Z2809 u63 63),Z7314,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4628 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1347 90),(R Z5481 u103 103),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,Z6428,Z2203,Z2203⟩,⟨(R u60 Z3061 60),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,Z4995,Z579,Z579⟩,⟨(R u93 Z1484 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6680,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3496,Z7718,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z5194,Z985,Z985⟩,⟨(R Z1788 u36 36),Z6116,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2612 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4336,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 Z1151 24),(R Z5355 u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1996,(R (R Z6308 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u24 Z2850 24),(R (R Z7403 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z498,(R (R Z4708 u63 63) u127 127),Z498,Z498⟩,⟨Z1374,(R Z5534 u103 103),Z1374,Z1374⟩,⟨Z2243,(R Z6532 u64 64),Z2243,Z2243⟩,⟨Z3310,(R Z7500 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨Z1500,(R Z5828 u103 103),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3632,(R Z7779 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4117 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1002 24),(R (R Z5221 u63 63) u127 127),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u100 Z1865 100) u108 108),Z6154,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R Z2676 u124 124),Z7150,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4491,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5391 u103 103),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2070,(R (R Z6338 u16 16) u80 80),Z2070,Z2070⟩,⟨(R Z2889 u88 88),(R (R Z7438 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z532,Z4923,Z532,Z532⟩,⟨Z1404,Z5572,Z1404,Z1404⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6576 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3335,Z7586,Z3335,Z3335⟩⟩,⟨⟨Z722,Z5077,Z722,Z722⟩,⟨(R u29 Z1564 29),Z5962,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6807,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3680,(R (R Z7822 u64 64) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4186 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z5264,Z1031,Z1031⟩,⟨Z1936,Z6210,Z1936,Z1936⟩,⟨Z2757,(R (R Z7196 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4551 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1223 24),Z5427,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2152,Z6380,Z2152,Z2152⟩,⟨Z2999,(R (R Z7455 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z556,(R (R Z4951 u63 63) u127 127),Z556,Z556⟩,⟨(R u60 Z1433 60),(R (R Z5697 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2329,Z6624,Z2329,Z2329⟩,⟨Z3434,(R Z7698 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5104,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R Z6002 u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z6924,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,(R Z5165 u103 103),Z959,Z959⟩,⟨(R u100 Z1750 100),(R Z6076 u108 108),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2576 49),(R Z7015 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4284 u103 103),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1127,Z5323,Z1127,Z1127⟩,⟨Z1969,Z6272,Z1969,Z1969⟩,⟨(R (R Z2834 u103 103) u127 127),Z7351,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R (R (R Z4648 u63 63) u103 103) u127 127),Z459,Z459⟩,⟨(R u90 Z1352 90),Z5490,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2211,Z6440,Z2211,Z2211⟩,⟨(R u60 Z3068 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z588 u16 16),Z5008,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5792 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),(R Z6700 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3506,(R Z7722 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z990 24),Z5201,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1801 100),Z6128,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2616 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4347,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1167,(R (R Z5362 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2032,(R (R Z6316 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u24 Z2859 24),(R (R Z7409 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u90 Z502 90),Z4904,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1385,(R (R Z5541 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2249,Z6540,Z2249,Z2249⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7521 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5057,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5842 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2469,(R (R Z6779 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3639,(R Z7797 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1006 24),Z5229,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6170,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u113 Z2719 113),(R Z7155 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4511 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5399,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u45 Z2084 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z541,Z4930,Z541,Z541⟩,⟨Z1409,(R (R Z5583 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,Z7609,Z3352,Z3352⟩⟩,⟨⟨(R Z747 u16 16),Z5083,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),(R Z6838 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3707,Z7840,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),Z5281,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1942,Z6224,Z1942,Z1942⟩,⟨Z2772,Z7239,Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4595,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5448,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2161,(R Z6398 u64 64),Z2161,Z2161⟩,⟨Z3019,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z560,Z4959,Z560,Z560⟩,⟨Z1444,Z5718,Z1444,Z1444⟩,⟨(R u45 Z2333 45),(R Z6636 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,Z7702,Z3454,Z3454⟩⟩,⟨⟨Z883,Z5109,Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),Z6012,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z5174,Z968,Z968⟩,⟨(R u100 Z1754 100),Z6096,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2588 49),Z7060,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4309 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,Z5331,Z1141,Z1141⟩,⟨Z1974,Z6282,Z1974,Z1974⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7370 u108 108),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z486,(R (R Z4671 u63 63) u127 127),Z486,Z486⟩,⟨(R u90 Z1356 90),(R (R Z5498 u63 63) u127 127),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2233,Z6500,Z2233,Z2233⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z594,Z5025,Z594,Z594⟩,⟨(R u93 Z1492 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3591,Z7743,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z994 24),(R (R Z5207 u63 63) u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u100 Z1848 100),Z6136,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u60 Z2646 60),(R Z7121 u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z283,(R (R Z4368 u63 63) u127 127),Z283,Z283⟩,⟨(R Z1195 u88 88),Z5367,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u8 Z2039 8),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2871,(R (R Z7417 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z507,Z4909,Z507,Z507⟩,⟨Z1392,(R (R Z5558 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u60 Z2258 60),Z6548,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3319,(R Z7547 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z694 u16 16),(R Z5065 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6786 u16 16) u80 80) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3645,(R (R Z7802 u64 64) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,Z5247,Z1017,Z1017⟩,⟨(R u45 Z1886 45),Z6184,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u62 Z2736 62),Z7161,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z320,(R Z4523 u103 103),Z320,Z320⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5411 u63 63) u127 127),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u109 Z2116 109),Z6352,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,(R (R Z7447 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z545,Z4938,Z545,Z545⟩,⟨Z1413,(R (R Z5662 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z6600 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3392,(R (R Z7617 u64 64) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z772 u80 80),Z5090,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z5980,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z6885,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4224 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z5288 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z6238,Z1947,Z1947⟩,⟨(R Z2782 u126 126),(R (R Z7296 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z366 8),Z4607,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1336 90),(R Z5456 u103 103),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2185 u108 108),Z6412,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7464 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z564,Z4967,Z564,Z564⟩,⟨(R u90 Z1451 90),(R Z5726 u103 103),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6652 u64 64) u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3460,Z7707,Z3460,Z3460⟩⟩,⟨⟨(R u90 Z920 90),(R Z5130 u103 103),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6022,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5183,Z980,Z980⟩,⟨Z1765,Z6108,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),Z5336,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,(R (R Z6296 u16 16) u80 80),Z1984,Z1984⟩,⟨Z2843,(R (R Z7382 u64 64) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z492,(R (R Z4691 u63 63) u127 127),Z492,Z492⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R Z2238 u108 108),Z6516,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z5035 u63 63) u103 103) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),(R Z5819 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6747 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3615,(R Z7775 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R Z5214 u103 103),Z998,Z998⟩,⟨(R u100 Z1856 100),(R Z6144 u108 108),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2664 100),Z7137,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z293,Z4396,Z293,Z293⟩,⟨(R Z1199 u88 88),Z5383,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2046 8),(R (R Z6330 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2878,(R (R Z7434 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z522,Z4917,Z522,Z522⟩,⟨Z1396,(R Z5562 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z6564,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3326,Z7580,Z3326,Z3326⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5072 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5910,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3672,(R Z7807 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4163,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1024,Z5259,Z1024,Z1024⟩,⟨(R Z1920 u103 103),Z6200,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 Z2749 62),(R Z7181 u108 108),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4531,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5422,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7451 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z550,Z4945,Z550,Z550⟩,⟨(R u60 Z1422 60),(R Z5683 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2324 109),Z6612,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R Z7622 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5096,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5994,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6893,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4250 u63 63) u127 127),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1088 93),Z5299,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1953,Z6252,Z1953,Z1953⟩,⟨(R Z2786 u126 126),(R (R Z7301 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z406,(R (R Z4620 u63 63) u127 127),Z406,Z406⟩,⟨(R u90 Z1343 90),(R (R Z5463 u63 63) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2189,Z6420,Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z569,Z4973,Z569,Z569⟩,⟨(R u29 Z1468 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z6668,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R Z7712 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u90 Z926 90),(R Z5140 u103 103),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6036,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6963,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5157 u103 103),Z941,Z941⟩,⟨(R Z1736 u36 36),Z6064,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2558 113),Z7001,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z181,Z4260,Z181,Z181⟩,⟨(R u24 Z1108 24),Z5318,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1966,Z6264,Z1966,Z1966⟩,⟨Z2810,Z7344,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z446 65),(R Z4635 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1348 90),(R Z5482 u103 103),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,Z6432,Z2204,Z2204⟩,⟨(R u60 Z3062 60),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z580,(R (R Z5001 u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1485 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u126 126),(R Z6688 u64 64),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3498,Z7719,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z986,Z5196,Z986,Z986⟩,⟨(R Z1789 u36 36),Z6118,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4340 u103 103),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u24 Z1154 24),Z5356,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1999,(R (R Z6310 u16 16) u80 80),Z1999,Z1999⟩,⟨Z2852,(R (R Z7405 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4718 u63 63) u127 127),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1377,Z5535,Z1377,Z1377⟩,⟨(R u60 Z2245 60),Z6534,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7513,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5046 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6768,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3633,(R (R Z7781 u64 64) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4118 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z5223,Z1003,Z1003⟩,⟨(R (R u100 Z1866 100) u108 108),Z6156,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2682 49),(R Z7151 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z4492,Z298,Z298⟩,⟨(R u24 Z1205 24),(R Z5392 u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u100 Z2073 100),(R (R Z6340 u16 16) u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2890 u88 88),(R (R Z7439 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z536,Z4926,Z536,Z536⟩,⟨Z1406,Z5573,Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R Z7587 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z724,Z5079,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5964,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R Z6817 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3682,(R (R Z7829 u64 64) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4187 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,(R (R Z5267 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1937,Z6212,Z1937,Z1937⟩,⟨Z2763,(R (R Z7197 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4552 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1254,(R (R Z5430 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2156,Z6386,Z2156,Z2156⟩,⟨(R u60 Z3002 60),(R (R Z7456 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z557,Z4952,Z557,Z557⟩,⟨(R u90 Z1440 90),(R (R Z5701 u63 63) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2330 45),(R Z6628 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3439,Z7699,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5106,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R Z6004 u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z6925 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R Z5166 u103 103),Z960,Z960⟩,⟨(R u100 Z1751 100),Z6080,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2578 49),(R Z7017 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u72 72),Z4288,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1128,(R (R Z5326 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1971,Z6276,Z1971,Z1971⟩,⟨(R Z2835 u127 127),Z7362,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z466,Z4651,Z466,Z466⟩,⟨(R u90 Z1353 90),(R (R Z5493 u63 63) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2212,Z6444,Z2212,Z2212⟩,⟨(R u60 Z3072 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5011 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6704,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3545,Z7723,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z5202,Z991,Z991⟩,⟨(R Z1817 u103 103),Z6130,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z4356,Z267,Z267⟩,⟨Z1186,Z5364,Z1186,Z1186⟩,⟨Z2033,(R (R Z6318 u16 16) u80 80),Z2033,Z2033⟩,⟨Z2867,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z503,Z4905,Z503,Z503⟩,⟨Z1388,(R Z5551 u103 103),Z1388,Z1388⟩,⟨(R u60 Z2252 60),(R Z6542 u108 108),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7532 u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5058,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5846 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2475,(R (R Z6780 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3641,(R Z7798 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,⟨(R u24 Z1007 24),Z5230,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z6176 u16 16) u80 80),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u113 Z2726 113),(R Z7156 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4512 u63 63) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u24 Z1210 24),(R (R Z5402 u63 63) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2089 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2921 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4931,Z542,Z542⟩,⟨Z1410,(R Z5655 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z7611 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z748 u16 16),Z5084,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),(R Z6856 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1943,Z6228,Z1943,Z1943⟩,⟨Z2773,Z7240,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z360 8),Z4596,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1292 93),Z5450,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R Z6400 u64 64),Z2182,Z2182⟩,⟨Z3041,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z561,Z4960,Z561,Z561⟩,⟨Z1445,Z5719,Z1445,Z1445⟩,⟨(R u45 Z2334 45),(R Z6640 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,Z7703,Z3455,Z3455⟩⟩,⟨⟨Z906,Z5111,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6014,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5177 u63 63) u127 127),Z969,Z969⟩,⟨Z1755,(R Z6100 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2589 49),(R Z7061 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4310 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),(R Z5332 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z6284,Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),Z7371,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4672 u63 63) u127 127),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1357 90),(R (R Z5502 u63 63) u127 127),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2235,Z6504,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7484 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z599,(R (R Z5028 u63 63) u127 127),Z599,Z599⟩,⟨(R u93 Z1493 93),Z5807,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6729,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3594,(R Z7747 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z995 24),Z5208,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u100 Z1850 100),Z6138,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2651 u36 36),Z7122,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z290,Z4378,Z290,Z290⟩,⟨(R Z1196 u88 88),Z5369,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u8 Z2040 8),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2872,(R (R Z7419 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z512,Z4912,Z512,Z512⟩,⟨Z1393,(R Z5559 u103 103),Z1393,Z1393⟩,⟨(R u60 Z2261 60),Z6552,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,Z7552,Z3320,Z3320⟩⟩,⟨⟨(R Z695 u16 16),Z5066,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 (R u90 Z1531 90) 93),(R (R Z5859 u63 63) u127 127),(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R Z2485 u80 80),(R (R Z6787 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3649,Z7803,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5251,Z1018,Z1018⟩,⟨(R u109 Z1905 109),Z6192,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2742 62),(R Z7169 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z340,(R Z4524 u103 103),Z340,Z340⟩,⟨(R u24 Z1214 24),(R (R Z5414 u63 63) u127 127),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R Z7448 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z546,Z4940,Z546,Z546⟩,⟨Z1419,(R Z5672 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2321 109),(R Z6602 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3393,Z7618,Z3393,Z3393⟩⟩,⟨⟨(R Z773 u80 80),Z5091,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1604 u127 127),Z5988,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2517 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4228,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6240,Z1948,Z1948⟩,⟨Z2783,(R (R Z7298 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4608,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u90 Z1337 90),Z5457,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2186 u108 108),Z6414,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7465 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4968,Z565,Z565⟩,⟨(R u90 Z1453 90),(R Z5728 u103 103),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2338 45),Z6656,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7708,Z3462,Z3462⟩⟩,⟨⟨Z921,Z5131,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6024,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,(R (R Z5186 u63 63) u127 127),Z981,Z981⟩,⟨Z1782,(R (R Z6110 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4325,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1146,(R (R Z5339 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1987,(R (R Z6298 u16 16) u80 80),Z1987,Z1987⟩,⟨(R u24 Z2844 24),(R (R Z7398 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4692 u63 63) u127 127),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1368,Z5528,Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z6520,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7490,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z5036,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1497 93),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6748,Z2435,Z2435⟩,⟨Z3618,(R Z7776 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5215,Z999,Z999⟩,⟨(R u100 Z1857 100),Z6146,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u100 Z2666 100),(R Z7138 u108 108),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z294 u72 72),Z4406,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1200,Z5386,Z1200,Z1200⟩,⟨(R u8 Z2050 8),(R (R Z6332 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2880,(R (R Z7435 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z525,(R (R Z4920 u63 63) u127 127),Z525,Z525⟩,⟨Z1400,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2299 45),(R Z6568 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R Z7581 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z719 u80 80),Z5073,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z5956,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3675,(R Z7818 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,(R Z5260 u103 103),Z1025,Z1025⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,⟨Z2750,(R (R Z7191 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4539,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5423 u103 103),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2144,(R Z6374 u108 108),Z2144,Z2144⟩,⟨(R u90 Z2982 90),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z551,Z4946,Z551,Z551⟩,⟨(R u60 Z1423 60),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),Z6614,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,Z7688,Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5098,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,Z5996,Z1639,Z1639⟩,⟨Z2522,(R Z6894 u108 108),Z2522,Z2522⟩,Z3733⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4251 u63 63) u127 127),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1095,(R (R Z5302 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1954,Z6254,Z1954,Z1954⟩,⟨Z2787,(R (R Z7303 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R Z4623 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1344 90),Z5474,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2197,(R Z6422 u108 108),Z2197,Z2197⟩,⟨(R u60 Z3055 60),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,Z4975,Z573,Z573⟩,⟨(R u29 Z1471 29),Z5738,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),(R Z6670 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3488,(R Z7713 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z927 90),Z5141,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1712,(R (R Z6041 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6982,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z5161,Z957,Z957⟩,⟨Z1737,Z6068,Z1737,Z1737⟩,⟨Z2574,(R Z7009 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u100 Z182 100),Z4272,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z1111 24),Z5320,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1967,(R Z6268 u108 108),Z1967,Z1967⟩,⟨Z2817,Z7345,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),(R Z4636 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1349 90),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2209,Z6434,Z2209,Z2209⟩,⟨(R u60 Z3066 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z581,(R Z5004 u103 103),Z581,Z581⟩,⟨(R u93 Z1486 93),(R Z5790 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6692,Z2382,Z2382⟩,⟨Z3500,Z7720,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,Z5197,Z988,Z988⟩,⟨(R u100 Z1799 100),Z6120,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2614 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4342,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1155 24),Z5358,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2001,(R (R Z6312 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u24 Z2853 24),(R (R Z7406 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z500,(R (R Z4719 u63 63) u127 127),Z500,Z500⟩,⟨Z1380,Z5536,Z1380,Z1380⟩,⟨Z2246,Z6536,Z2246,Z2246⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z7516,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5050 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6771,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3635,Z7784,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4119 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z5224,Z1004,Z1004⟩,⟨(R u100 Z1867 100),Z6164,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2708 113),(R Z7152 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4498,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5393 u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6341 u16 16) u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2891 u88 88),(R (R Z7441 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z538,Z4928,Z538,Z538⟩,⟨Z1407,(R (R Z5576 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6580,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z7598 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z745 u16 16),(R Z5080 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z5966,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6831,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,(R Z7830 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4188 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),(R Z5277 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1940,Z6216,Z1940,Z1940⟩,⟨Z2764,(R (R Z7199 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4591 u103 103),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z5443,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2157,Z6390,Z2157,Z2157⟩,⟨(R u60 Z3007 60),(R (R Z7457 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z558,Z4955,Z558,Z558⟩,⟨(R u90 Z1441 90),(R (R Z5704 u63 63) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2331 45),(R Z6630 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,Z7700,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5107 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6006,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R Z5168 u103 103),Z962,Z962⟩,⟨(R u100 Z1752 100),Z6088,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2579 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4298,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1131,Z5328,Z1131,Z1131⟩,⟨Z1972,Z6278,Z1972,Z1972⟩,⟨(R Z2836 u103 103),(R Z7363 u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z472,Z4660,Z472,Z472⟩,⟨(R u90 Z1354 90),Z5494,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2230,(R Z6448 u64 64),Z2230,Z2230⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7479 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z5021 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z5798,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),(R Z6708 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3572,Z7730,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z5203,Z992,Z992⟩,⟨(R u100 Z1845 100),Z6132,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2626,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z281,(R (R Z4365 u63 63) u127 127),Z281,Z281⟩,⟨Z1193,(R Z5365 u103 103),Z1193,Z1193⟩,⟨(R u8 Z2034 8),(R (R Z6320 u16 16) u80 80),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2868,(R (R Z7415 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z504 90),Z4906,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1389,Z5552,Z1389,Z1389⟩,⟨(R u60 Z2254 60),(R Z6544 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7533,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u90 Z1527 90) 93),(R (R Z5849 u63 63) u127 127),(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R Z2482 u108 108),(R (R Z6782 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3642,(R Z7800 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4147,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1008 24),Z5231,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨Z2731,(R (R Z7157 u64 64) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z310 8),Z4519,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5404,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u109 Z2110 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R (R Z4936 u63 63) u127 127),Z543,Z543⟩,⟨Z1411,Z5656,Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z7612 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z767,(R (R Z5087 u63 63) u127 127),Z767,Z767⟩,⟨(R u93 Z1590 93),Z5974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6862 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4218,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1041 u88 88),(R Z5286 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1945,(R (R Z6234 u16 16) u80 80),Z1945,Z1945⟩,⟨Z2776,(R Z7265 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4599,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1293 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),Z6408,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3045,(R (R Z7462 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z562,Z4962,Z562,Z562⟩,⟨Z1447,(R (R Z5724 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6644 u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3456,(R Z7705 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z5114 u63 63) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,Z5179,Z971,Z971⟩,⟨Z1756,Z6102,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z7066,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4312 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),Z5333,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z6288,Z1976,Z1976⟩,⟨Z2840,Z7375,Z2840,Z2840⟩⟩,⟨⟨Z489,Z4679,Z489,Z489⟩,⟨(R u90 Z1358 90),(R (R Z5505 u63 63) u127 127),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2236 u108 108),(R Z6508 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R Z5029 u103 103),Z605,Z605⟩,⟨(R u93 Z1494 93),(R (R Z5810 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3613,(R Z7769 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z996 24),Z5211,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u100 Z1851 100),Z6140,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2660 100),Z7125,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z291,Z4386,Z291,Z291⟩,⟨(R Z1197 u88 88),(R (R Z5372 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,(R (R Z6326 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2874,(R (R Z7421 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z518,(R Z4913 u103 103),Z518,Z518⟩,⟨Z1394,(R Z5560 u103 103),Z1394,Z1394⟩,⟨(R Z2264 u36 36),Z6556,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3323,Z7554,Z3323,Z3323⟩⟩,⟨⟨Z696,Z5067,Z696,Z696⟩,⟨(R u93 (R u90 Z1532 90) 93),(R (R Z5865 u63 63) u127 127),(R u93 (R u90 Z1532 90) 93),(R u93 (R u90 Z1532 90) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6788 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3651,Z7805,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4159 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1019,Z5254,Z1019,Z1019⟩,⟨(R u109 Z1906 109),Z6194,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2745 62),(R (R Z7173 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z343,Z4527,Z343,Z343⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5419,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7449 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z547,Z4941,Z547,Z547⟩,⟨(R u60 Z1420 60),(R (R Z5679 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),(R Z6604 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,Z7619,Z3395,Z3395⟩⟩,⟨⟨(R Z774 u80 80),Z5093,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z5990,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z6890,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩⟩,⟨⟨⟨Z139,Z4232,Z139,Z139⟩,⟨(R u93 Z1082 93),Z5292,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z6242,Z1950,Z1950⟩,⟨(R Z2784 u126 126),(R (R Z7299 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4618 u63 63) u127 127),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u90 Z1341 90),Z5458,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7466 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z567,(R Z4971 u103 103),Z567,Z567⟩,⟨Z1456,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1456,Z1456⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6660,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3463,Z7709,Z3463,Z3463⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z5137 u63 63) u127 127),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6948,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R Z5189 u63 63) u127 127),Z983,Z983⟩,⟨Z1783,(R (R Z6112 u16 16) u80 80),Z1783,Z1783⟩,⟨(R u113 Z2604 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4327,Z244,Z244⟩,⟨(R Z1147 u88 88),Z5352,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1989,(R (R Z6300 u16 16) u80 80),Z1989,Z1989⟩,⟨Z2846,(R (R Z7400 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z496,(R (R Z4706 u63 63) u127 127),Z496,Z496⟩,⟨Z1369,(R (R Z5531 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6524,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7495,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5038,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),(R Z5824 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u64 64),(R (R Z6749 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3619,(R Z7777 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4095,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1000 24),Z5216,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u100 Z1860 100),Z6148,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2670 100),Z7143,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4418 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u24 Z1202 24),(R (R Z5389 u63 63) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u100 Z2067 100),(R (R Z6334 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2883,(R (R Z7436 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z528,Z4921,Z528,Z528⟩,⟨Z1401,Z5568,Z1401,Z1401⟩,⟨(R u45 Z2302 45),Z6570,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,Z7582,Z3328,Z3328⟩⟩,⟨⟨(R Z720 u80 80),Z5074,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5958,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3677,(R Z7820 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1029,Z5261,Z1029,Z1029⟩,⟨Z1930,Z6204,Z1930,Z1930⟩,⟨(R u62 Z2751 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4549 u63 63) u127 127),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5424,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2150,(R Z6376 u108 108),Z2150,Z2150⟩,⟨(R u90 Z2992 90),(R (R Z7453 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z554,Z4947,Z554,Z554⟩,⟨(R u60 Z1431 60),(R (R Z5692 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2326 109),Z6616,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3432,Z7689,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5101 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1645,Z5998,Z1645,Z1645⟩,⟨(R u49 Z2523 49),(R Z6900 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩⟩,⟨⟨⟨Z175,(R (R Z4252 u63 63) u127 127),Z175,Z175⟩,⟨(R u24 Z1096 24),(R (R Z5309 u63 63) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1957,Z6256,Z1957,Z1957⟩,⟨Z2797,(R (R Z7305 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),(R Z4624 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1345 90),Z5477,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2198,(R Z6424 u108 108),Z2198,Z2198⟩,⟨(R u60 Z3056 60),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,(R (R Z4978 u63 63) u127 127),Z574,Z574⟩,⟨(R u29 Z1473 29),Z5739,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),(R Z6672 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R Z7715 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z928,Z5142,Z928,Z928⟩,⟨(R Z1733 u36 36),(R (R Z6042 u16 16) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2555 113),Z6984,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5164 u63 63) u127 127),Z958,Z958⟩,⟨(R u100 Z1749 100),Z6072,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2575,Z7011,Z2575,Z2575⟩⟩,⟨⟨(R u100 Z183 100),Z4280,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1114,Z5321,Z1114,Z1114⟩,⟨Z1968,Z6270,Z1968,Z1968⟩,⟨Z2820,(R Z7346 u108 108),Z2820,Z2820⟩⟩,⟨⟨Z455,(R (R (R Z4647 u63 63) u103 103) u127 127),Z455,Z455⟩,⟨(R u90 Z1350 90),Z5488,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2210,Z6436,Z2210,Z2210⟩,⟨(R u60 Z3067 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z585,Z5005,Z585,Z585⟩,⟨(R u93 Z1487 93),(R Z5791 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,Z7721,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z5200 u103 103),Z989,Z989⟩,⟨(R u100 Z1800 100),Z6126,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2615 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4344,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 Z1158 24),Z5359,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2030,(R (R Z6314 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u24 Z2856 24),(R (R Z7407 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4720 u63 63) u127 127),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1384,Z5538,Z1384,Z1384⟩,⟨(R u60 Z2248 60),Z6538,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7517,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5053 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5839,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6772 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3637,(R Z7796 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4120 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5228,Z1005,Z1005⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6168 u64 64),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2713 113),(R Z7154 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R Z4510 u63 63) u127 127),Z300,Z300⟩,⟨(R u24 Z1208 24),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2083,(R (R Z6342 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z2892 u88 88),(R (R Z7442 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z539,(R Z4929 u103 103),Z539,Z539⟩,⟨Z1408,(R (R Z5580 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z7606,Z3351,Z3351⟩⟩,⟨⟨(R Z746 u16 16),Z5081,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5968,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z6837,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3688,(R (R Z7832 u64 64) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4196,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),Z5278,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1941,Z6220,Z1941,Z1941⟩,⟨Z2770,(R (R Z7200 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z357 8),(R Z4592 u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5447,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2159,Z6396,Z2159,Z2159⟩,⟨(R u60 Z3009 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z559,Z4957,Z559,Z559⟩,⟨(R u90 Z1442 90),(R Z5717 u103 103),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6632 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3452,Z7701,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5108,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6008,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R (R (R Z5171 u63 63) u103 103) u127 127),Z967,Z967⟩,⟨(R u100 Z1753 100),Z6092,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2587 49),Z7059,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z218,Z4300,Z218,Z218⟩,⟨Z1140,Z5329,Z1140,Z1140⟩,⟨Z1973,Z6280,Z1973,Z1973⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7369 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4670 u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1355 90),Z5495,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2231,Z6496,Z2231,Z2231⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7481 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z593,Z5023,Z593,Z593⟩,⟨(R u93 Z1491 93),(R (R Z5801 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z6712 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3589,(R Z7734 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3946,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z5204,Z993,Z993⟩,⟨(R u100 Z1847 100),Z6134,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2628,Z7120,Z2628,Z2628⟩⟩,⟨⟨Z282,(R (R Z4366 u63 63) u127 127),Z282,Z282⟩,⟨Z1194,Z5366,Z1194,Z1194⟩,⟨Z2038,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2038,Z2038⟩,⟨Z2869,(R (R (R Z7416 u16 16) u80 80) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u90 Z505 90),Z4907,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1391,Z5555,Z1391,Z1391⟩,⟨Z2255,Z6546,Z2255,Z2255⟩,⟨Z3318,(R Z7546 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R u93 Z1528 93),Z5853,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6785 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3644,(R Z7801 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4148,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1009,(R (R Z5234 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u45 Z1873 45),Z6182,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z7160,Z2734,Z2734⟩⟩,⟨⟨Z317,Z4520,Z317,Z317⟩,⟨(R u24 Z1212 24),(R (R Z5407 u63 63) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4937,Z544,Z544⟩,⟨Z1412,Z5659,Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z6596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3366,(R Z7616 u108 108),Z3366,Z3366⟩⟩,⟨⟨(R Z771 u80 80),Z5088,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z6873 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4220,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z5287 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R (R Z6236 u16 16) u80 80),Z1946,Z1946⟩,⟨(R Z2781 u126 126),Z7266,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4600,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u90 Z1335 90),Z5455,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2184 u108 108),Z6410,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7463 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z563,(R (R Z4965 u63 63) u127 127),Z563,Z563⟩,⟨(R u90 Z1450 90),(R Z5725 u103 103),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2336 45),(R Z6648 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7706,Z3458,Z3458⟩⟩,⟨⟨(R Z908 u26 26),Z5127,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6020,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R (R Z5182 u63 63) u127 127),Z979,Z979⟩,⟨Z1763,Z6106,Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4313,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z5334,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1983,(R (R Z6294 u16 16) u80 80),Z1983,Z1983⟩,⟨Z2841,(R Z7376 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4690 u63 63) u127 127),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1359 90),(R Z5524 u103 103),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2237 u108 108),Z6512,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5032 u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R (R Z5813 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6737,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3614,Z7774,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4087,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5213,Z997,Z997⟩,⟨(R u100 Z1854 100),(R Z6142 u108 108),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2661,Z7126,Z2661,Z2661⟩⟩,⟨⟨Z292,(R Z4392 u103 103),Z292,Z292⟩,⟨(R Z1198 u88 88),(R Z5382 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u8 Z2045 8),(R (R Z6328 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2877,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z519,Z4915,Z519,Z519⟩,⟨Z1395,(R Z5561 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6560,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,Z7579,Z3325,Z3325⟩⟩,⟨⟨Z714,Z5069,Z714,Z714⟩,⟨(R u93 Z1534 93),Z5902,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6789 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3671,Z7806,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4160 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,(R (R Z5257 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u109 Z1917 109),Z6196,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2748 62),Z7177,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z347 u72 72),Z4528,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u24 Z1216 24),Z5420,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2128 109),Z6366,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2952 62),(R (R Z7450 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z548,(R Z4944 u103 103),Z548,Z548⟩,⟨Z1421,(R Z5681 u103 103),Z1421,Z1421⟩,⟨(R u109 Z2323 109),Z6608,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3399,Z7620,Z3399,Z3399⟩⟩,⟨⟨Z776,Z5095,Z776,Z776⟩,⟨(R u24 Z1611 24),Z5992,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2519 113),Z6892,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3726⟩⟩,⟨⟨⟨Z141,Z4238,Z141,Z141⟩,⟨(R u93 Z1083 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z6244,Z1951,Z1951⟩,⟨(R Z2785 u126 126),(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4619 u63 63) u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1342 90),Z5460,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2188 u108 108),Z6418,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3051 u127 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z568,Z4972,Z568,Z568⟩,⟨(R Z1464 u124 124),Z5734,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7710,Z3464,Z3464⟩⟩,⟨⟨(R u90 Z924 90),Z5139,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6952 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z5193,Z984,Z984⟩,⟨(R Z1787 u36 36),Z6114,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2605 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4328,Z247,Z247⟩,⟨Z1148,Z5354,Z1148,Z1148⟩,⟨Z1994,(R (R Z6306 u16 16) u80 80),Z1994,Z1994⟩,⟨(R u24 Z2847 24),(R (R Z7402 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4707 u63 63) u127 127),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨Z2241,Z6528,Z2241,Z2241⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7496,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5041 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),(R Z6757 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3620,(R Z7778 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1001 24),Z5218,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1863 100),Z6152,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2673 100),(R Z7145 u108 108),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4420 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u24 Z1203 24),(R Z5390 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u100 Z2068 100),(R (R Z6336 u16 16) u80 80),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2888 u88 88),(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z531,Z4922,Z531,Z531⟩,⟨Z1402,(R (R Z5571 u63 63) u127 127),Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z6572,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3333,Z7583,Z3333,Z3333⟩⟩,⟨⟨(R Z721 u80 80),Z5076,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5960,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z6805 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3679,(R Z7821 u108 108),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4176,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1030,Z5262,Z1030,Z1030⟩,⟨Z1931,(R Z6208 u108 108),Z1931,Z1931⟩,⟨(R u62 Z2754 62),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4550 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5425,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2151,Z6378,Z2151,Z2151⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z555,Z4948,Z555,Z555⟩,⟨(R u60 Z1432 60),Z5694,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2328 109),Z6620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3433,Z7692,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5103,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6000,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6912,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4256,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1106 24),Z5313,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1962,Z6258,Z1962,Z1962⟩,⟨(R Z2808 u63 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4627 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1346 90),(R (R Z5480 u63 63) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2199,Z6426,Z2199,Z2199⟩,⟨(R u60 Z3060 60),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z575,Z4991,Z575,Z575⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5742 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2362 109),Z6676,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3495,(R Z7716 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z932,Z5144,Z932,Z932⟩,⟨(R Z1734 u36 36),(R (R Z6044 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2556 113),Z6987,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31225 ok31225)
