import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s30465 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 936849882931986452) (lf 155653)) (node (lf 100617059360903) (lf 8855211858086892765208) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 8265060175009817395246) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370119) (lf 3359103) (lf 1153049058962374692) (lf 110511187370119)) (node (lf 131403384938639) (lf 7527055294175667142684) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 7896161326730020814902) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 1099005862830047336) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 945853788618670227) (lf 94568939094056) (lf 8560226106682844512324) (lf 945853788618670227)) (node (lf 135802102669479) (lf 98966650126366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 8781532959386884407304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 13690830915) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 1008916274136809512) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 936833944174329870) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 9003074034455920082956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1108015258624950292) (lf 1597587)) (node (lf 10920724715757726105608) (lf 109961363914776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 963880284776317062) (lf 8264961099116549947444) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 140754334040102) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 711654507528044572) (lf 8560226090190170095654) (lf 13624270987)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301325) (lf 131954281152576) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856946281) (lf 140754334629998) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279848181778) (lf 783720904101576748) (lf 9003056051943247773766) (lf 84023517546408279848181778)) (node (lf 31339772813353) (lf 7896125284738862252062) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108003719927611542) (lf 891797947497889800) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805189939383) (lf 1153055654153191432) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 1080987063388209192) (lf 16980091053) (lf 16980091053)) (node (lf 794705) (lf 138001057775636) (lf 794705) (lf 794705)) (node (lf 3293449) (lf 7674584203072756809742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 9076861016248450646038) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 711654505716105244) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874309) (lf 8855355988668131672116) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 1044942876092203076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774704907278172292) (lf 963856087935901724) (lf 9076680890955053170744) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 131951865233436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 9298113886230101524552) (lf 6510223437) (lf 6510223437)) (node (lf 16175177961) (lf 8781289765007005958152) (lf 16175177961) (lf 16175177961))) (node (node (lf 118208171532423) (lf 1080971124630487086) (lf 9003074085033454960744) (lf 118208171532423)) (node (lf 101717107974297) (lf 9298239963929923944478) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 8560027917512914272268) (lf 2072827) (lf 2072827))) (node (node (lf 237593) (lf 1135039060579942512) (lf 237593) (lf 237593)) (node (lf 12819292335) (lf 7379562415175108132908) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 8560172033800502018062) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 7674728330355460833316) (lf 10134560903)) (node (lf 1433647) (lf 918820090991149084) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 7822284278442500816950) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 1130534361642156102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739465) (lf 918841536971112478) (lf 1153049060304551992) (lf 1006739465)) (node (lf 65424767508519) (lf 963857187447570462) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 9298167931624653324364) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893641) (lf 954868679756505152) (lf 1677893641) (lf 1677893641)) (node (lf 1548443) (lf 1135006070465789992) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1130534357749841932) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 9002839847275296391180) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 936838892849070116) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 1153049057485979662) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1107986671322202132) (lf 1106053)) (node (lf 1035927981061849222) (lf 6715425574329711493144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 131953073193006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 1130517866820010022) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960357789828) (lf 3473791) (lf 1153055656032239652) (lf 109960357789828)) (node (lf 16174817455) (lf 7527082315773431414812) (lf 16174817455) (lf 16174817455)) (node (lf 100344237589254090412032012) (lf 8855401025763917086774) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 140754334580840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 109962102112296) (lf 9003056050843736145988) (lf 46732801155093)) (node (lf 135801968418967) (lf 9297969747952281223198) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839052823) (lf 1130481580922486792) (lf 5839052823) (lf 5839052823)) (node (lf 1135041812513849524) (lf 8781541966586139164680) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302683) (lf 963882476215304259) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 954875276826345512) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1062934733740933134) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 1153052355886694412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 7674584207470803320854) (lf 1409359877)) (node (lf 3154485291) (lf 116558433779736) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1044936279022436408) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 783712101566103580) (lf 9003056034351061729318) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 8265006121918684200988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 9298113881832055013440) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171728) (lf 630578715964833800) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615582834835) (lf 11544059948) (lf 8707908152260916215888) (lf 100615582834835)) (node (lf 4362543159) (lf 116558836432926) (lf 4362543159) (lf 4362543159)) (node (lf 712789) (lf 1044920334828765192) (lf 712789) (lf 712789)) (node (lf 1112522164304265398) (lf 6789041407241773760524) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 855771350710796430) (lf 16913031292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 127553751547924) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195157) (lf 9076536752677232869390) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3228003) (lf 8560036937906308562980) (lf 1105927)) (node (lf 11068532865973856010252) (lf 6715326497336932417564) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 123157382692916) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 1080953531236483100) (lf 9002902921859335503928) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 8855392004271011168284) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 116561923440716) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419314385) (lf 738665108095533064) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 1153052362060709992) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 11543085096) (lf 101717040857240) (lf 101717040857240)) (node (lf 12765570287955020955674) (lf 747674506507804684) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037532) (lf 6789149493632830849036) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 794653) (lf 6420169582758764707864) (lf 794653) (lf 794653)) (node (lf 1441187619047702584) (lf 7527172396562072010796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1062934734277804054) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 8560181040999756775438) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 8560181053094384680996) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 1008892084880736284) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 936859236700815496) (lf 9298023804341949300790) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873069) (lf 140754334302278) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435940873) (lf 954849988058832926) (lf 1153051259327840312) (lf 5435940873)) (node (lf 65424633159703) (lf 6641602572536254922782) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 138552693194836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679253) (lf 8707610875103090622472) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677893641) (lf 1008911880586788928) (lf 1677893641) (lf 1677893641)) (node (lf 1564827) (lf 954863182198259752) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 140754333827084) (lf 1810525) (lf 1810525)) (node (lf 210014103650366) (lf 8560181039900245147660) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88255274414894044026257412) (lf 8264852997332330070040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1062939682415673380) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 9076870019049658892302) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1098987168514752532) (lf 1597573)) (node (lf 57727112241189) (lf 8264952076524132401176) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 9298113871936450363438) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 734173610880778264) (lf 8707691956389057855526) (lf 1138699)) (node (lf 131954281660588) (lf 8264952078723155656732) (lf 131954281660588) (lf 131954281660588)) (node (lf 114912724082885) (lf 109964048269376) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 1130537662727225452) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371656237074) (lf 1335336) (lf 1153051260133146692) (lf 83418980840616371656237074)) (node (lf 7010591510958326464662) (lf 7379562407478526738462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 738675560167014408) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 9076734907762302648328) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 1135019264605519939) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 14362001448) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 1098963530759962638) (lf 794719) (lf 794719)) (node (lf 3449251) (lf 6051207674188580175886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 7674737329858134196246) (lf 2483134469)) (node (lf 11611234443) (lf 138548666662936) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 7527172400960118521908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161833) (lf 1071957876786708536) (lf 7584161833) (lf 7584161833))) (node (node (lf 5167751181) (lf 864776894858919964) (lf 1153051258119880742) (lf 5167751181)) (node (lf 29140480991253) (lf 7822338307344378200092) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707800064226900869260) (lf 9298077857433082495048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419363561) (lf 7231754255613330292744) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171548823) (lf 1135014320024813612) (lf 9003074071839315427408) (lf 118208171548823)) (node (lf 4362543157) (lf 138549069316126) (lf 4362543157) (lf 4362543157)) (node (lf 712729) (lf 1071941932593037320) (lf 712729) (lf 712729)) (node (lf 974953) (lf 828739301008375820) (lf 974953) (lf 974953))) (node (node (lf 8191210140077751713934) (lf 1080980466318344259) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652176) (lf 138004682096660) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277079) (lf 1153012773601722382) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 7305739405685070168100) (lf 4764803079)) (node (lf 12684992677) (lf 7822131141761518780444) (lf 12684992677) (lf 12684992677)) (node (lf 7047028745) (lf 9298113875234985246772) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 1130538759554515012) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911371) (lf 1135014318951071772) (lf 8781587028970692018232) (lf 96217938911371)) (node (lf 846777897163571364) (lf 8855446047466539712540) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 132506252353737) (lf 138552156323916) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014928) (lf 1062924286098046984) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7896026205551422750854) (lf 963877534855512118) (lf 9076870070726705397868) (lf 7896026205551422750854)) (node (lf 499755) (lf 11677319208) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 1130511268005314572) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 9076545758776975998988) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 303139) (lf 85772107743256) (lf 303139) (lf 303139)) (node (lf 12953559225) (lf 7822338316140471222316) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 140754333909014) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 8560226076996030562318) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 8781587017975575740452) (lf 13356032135)) (node (lf 11745452199) (lf 6641602571436743295004) (lf 11745452199) (lf 11745452199)) (node (lf 1044949476249731208) (lf 112162400469046) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823949) (lf 1130533262801600592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663565) (lf 963857187447791646) (lf 1153055657374416952) (lf 663565)) (node (lf 93696104703966975552176150) (lf 8264916051025648255006) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7852433429) (lf 131956428636256) (lf 7852433429) (lf 7852433429)) (node (lf 7852564533) (lf 7674674271766769500168) (lf 7852564533) (lf 7852564533))) (node (node (lf 466969) (lf 918844288233209928) (lf 466969) (lf 466969)) (node (lf 2056371) (lf 1135007169977434152) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 747682759824424974) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 9076734909961325903884) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1026915284114751620) (lf 900803493189976088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926090784102505085681668) (lf 8264952088618760306734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 1098968476816801819) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 747687700647411732) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1107999865461932052) (lf 1597575)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 7084369478396991160372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 10201096216) (lf 1153022670817132582) (lf 9597722763)) (node (lf 3691421747) (lf 7527091322972686172188) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 8265060184905422045248) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268718) (lf 1099009161364930670) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 47832447000599) (lf 123158389325864) (lf 8707800060372300988486) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 8265006123018195828766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 828747552714588168) (lf 135804116066455) (lf 135804116066455)) (node (lf 974903) (lf 9076842994153359736840) (lf 974903) (lf 974903))) (node (node (lf 103364630364300) (lf 15033720928) (lf 103364630364300) (lf 103364630364300)) (node (lf 12685058221) (lf 1008922871206674472) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 140754333843470) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 6125057700878335901710) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 8781587010278994346006) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 8265105198911463276568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028807) (lf 112162266251316) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 140754334187576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835723) (lf 10940022812) (lf 7305793459875714990136) (lf 112711552835723)) (node (lf 64325255864341) (lf 9298077833243826683932) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 138551887888456) (lf 1712209) (lf 1712209)) (node (lf 17248952559) (lf 8707493781512778776584) (lf 17248952559) (lf 17248952559))) (node (node (lf 100615985488019) (lf 11678277678) (lf 1153052360450097232) (lf 100615985488019)) (node (lf 4362543129) (lf 9298113863140357341214) (lf 4362543129) (lf 4362543129)) (node (lf 794697) (lf 1107970729612066824) (lf 794697) (lf 794697)) (node (lf 7852597305) (lf 6125057699778824273932) (lf 7852597305) (lf 7852597305))) (node (node (lf 253977) (lf 1080981571400237142) (lf 253977) (lf 253977)) (node (lf 516127) (lf 9297969755648862617644) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 738675561106538518) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 9002839848374808018958) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 9002839860469435924516) (lf 2617434119)) (node (lf 15906218125) (lf 9297870667660967264284) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035271) (lf 9298167918430513791028) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 1130531063107223622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95667109314694) (lf 810737553727979550) (lf 8707908139066776682552) (lf 95667109314694)) (node (lf 1098981675319574692) (lf 819741997224230942) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 131956429430984) (lf 9298113888429124780108) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443662547) (lf 6789140484234552836104) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910025) (lf 12886237248) (lf 1153056760509939822) (lf 1677910025)) (node (lf 11584834534455200006170) (lf 918833285130780712) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1044920335097200652) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 7674674273965792755724) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351843) (lf 9297861658262689251352) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 117659287601196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349)) (node (lf 3457321) (lf 8707908115977032499214) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2751668233) (lf 3441021) (lf 8707908128071660404772) (lf 2751668233)) (node (lf 16040452263) (lf 7895981168451274506268) (lf 16040452263) (lf 16040452263)) (node (lf 1053954476615417994) (lf 117659958689846) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057627309) (lf 140754334384208) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 1080971123556745246) (lf 8781541999571487998020) (lf 1543675923)) (node (lf 135802102669491) (lf 95668115193886) (lf 135802102669491) (lf 135802102669491)) (node (lf 134155184283858) (lf 9298167936022699835476) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664576181) (lf 1153022668803866632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268885128) (lf 963880282359513160) (lf 10268885128) (lf 10268885128)) (node (lf 9224227824150015983770) (lf 1080969471201902632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 882790748645785614) (lf 8389369885) (lf 8389369885)) (node (lf 141304157438144) (lf 9003056020057410568204) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 30239724216359) (lf 7379472332187444281368) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 8264961095818015064110) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 140754334023716) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 882796790993436692) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 1044936275599491092) (lf 155655)) (node (lf 819750800901554310) (lf 9297933715856727310360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 116559910174766) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 891803996086911014) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3383707) (lf 9076861023945032040484) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 95667980976156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 8265096208204882935862) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 1130537662458789992) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004465171) (lf 107213926793256) (lf 8707800059272789360708) (lf 29139004465171)) (node (lf 135802102669463) (lf 7822230222052832739358) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151127) (lf 698134917183275016) (lf 5839151127) (lf 5839151127)) (node (lf 134705544077493) (lf 1153029265873731592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 237595) (lf 13691805772) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 1080973869248479272) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1130517865209397262) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 9076861010750892507148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 140753461166100) (lf 7158066364012550996100)) (node (lf 10920940896786378440740) (lf 9298059816646293913624) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1035937878814244998) (lf 9297978767246163886132) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 1130511270958104632) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 878288799225069596) (lf 1153035864956862502) (lf 13624500363)) (node (lf 12282388627) (lf 7527136358968959959068) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323533) (lf 138551351017536) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946257) (lf 1130538762775740532) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84023517546404981246148614) (lf 864785697394393132) (lf 9076843028238220197958) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 8265060166213724373022) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 1130512367248523272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805928259798) (lf 1153056753664835592) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 2080563215) (lf 16107724912) (lf 2080563215) (lf 2080563215)) (node (lf 16980091037) (lf 1135030259721961512) (lf 16980091037) (lf 16980091037)) (node (lf 141302345490641) (lf 138001863180308) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 8560027918612425900046) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 11068532865973856059428) (lf 6346391615862070296604) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120437257) (lf 9298077846437966217268) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 1130531062973005892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918820095354028164) (lf 963856087936163868) (lf 1153029269094957112) (lf 918820095354028164)) (node (lf 93091568025198314593222676) (lf 138548935098396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965261) (lf 8265105225299742343240) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347153) (lf 9076437670186895654920) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118209782210711) (lf 864790095440904244) (lf 9076861061328427384936) (lf 118209782210711)) (node (lf 106115288719513) (lf 810742494416699432) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 1130481581190922252) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 9002749775282748817420) (lf 2056435) (lf 2056435))) (node (node (lf 4362313753) (lf 5829873772398985314328) (lf 4362313753) (lf 4362313753)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1130517865746268182) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 9002893891570336563214) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 8560172045895129923620) (lf 11208302727)) (node (lf 61026049810471) (lf 10469310492) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 7896071254737473241142) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016824881924623630630988) (lf 1130537660177088582) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 122893) (lf 10940039198) (lf 8781713129760258621496) (lf 122893)) (node (lf 30239992635415) (lf 1008893184392364062) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 117661971955796) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410069) (lf 954870336271843392) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 900819985864507432) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130537656284774412) (lf 2056395) (lf 2056395)) (node (lf 210014640652382) (lf 9076626823570268815372) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 29140078370853) (lf 86871619387416) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 8265105209906579554348) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1130517866685792292) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 9076861011850404134926) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1044942872669356052) (lf 1138821)) (node (lf 8486322024707295297670) (lf 7084360455804573614104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 138550143057966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1044926383417786406) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 3506559) (lf 1153056755543883812) (lf 900803497552822404)) (node (lf 16174817453) (lf 98966515908636) (lf 16174817453) (lf 16174817453)) (node (lf 100344827885064449117683724) (lf 8855446061760190873654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007367613317292) (lf 1071986464089030764) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004465157) (lf 109964249595944) (lf 9076843027138708570180) (lf 29139004465157)) (node (lf 105015642742935) (lf 100066161770526) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986667543) (lf 85221278121992) (lf 7986667543) (lf 7986667543)) (node (lf 1103514964915290292) (lf 9076689871766028861448) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 963882483530252364) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1008918473160097832) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130533258372415502) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 1153055654421626892) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 8560027923010472411158) (lf 2483101701)) (node (lf 3154468875) (lf 117657945423896) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453701) (lf 8265006135112823734324) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274537) (lf 1130531062167699512) (lf 7047274537) (lf 7047274537))) (node (node (lf 42334217674763) (lf 819740898585133084) (lf 9076843010646034153510) (lf 42334217674763)) (node (lf 1482805) (lf 9298023790048298139676) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 9298167925027583557696) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662138960) (lf 6051162634893771505672) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118207768879251) (lf 11543273516) (lf 9003056057440805912656) (lf 118207768879251)) (node (lf 3825655849) (lf 117658348077086) (lf 3825655849) (lf 3825655849)) (node (lf 5839167513) (lf 1130531058946473992) (lf 5839167513) (lf 5839167513)) (node (lf 135805122822326) (lf 8707502790911056789516) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999886538786652302) (lf 963886874261880867) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 138004279394324) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277077) (lf 1153011674090078222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 8707610890496253411364) (lf 1006706695)) (node (lf 11611234469) (lf 7084261378811794538524) (lf 11611234469) (lf 11611234469)) (node (lf 7047094345) (lf 131953475846196) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 1098986071620747332) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 1080949679992627228) (lf 1153030368606601272) (lf 918828892453707908)) (node (lf 103916265447589) (lf 9298113862040845713436) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 117661435084876) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248952553) (lf 747672307484491784) (lf 17248952553) (lf 17248952553))) (node (node (lf 7896026205551489900690) (lf 1135006073083625524) (lf 9076897090125446414440) (lf 7896026205551489900690)) (node (lf 105565532897432) (lf 1008900880973791272) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827037) (lf 747682759690207244) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037500) (lf 7674593209172499939340) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 532505) (lf 6715317487938654404632) (lf 532505) (lf 532505)) (node (lf 12953575609) (lf 109962706092076) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 1071941933532561430) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 8781541969884674048014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 9002902910864219226148) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 1080949679992406044) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560226109437932765320) (lf 109963377180726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639757) (lf 1044949473161969744) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 663567) (lf 954870333990141982) (lf 9076870042139403075640) (lf 663567)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 123159664394326) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 9002758780282980319240) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410069) (lf 1080969474624847936) (lf 3825410069) (lf 3825410069)) (node (lf 2056383) (lf 963870381587218472) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 85221680775182) (lf 8389402717) (lf 8389402717)) (node (lf 1720439936224313406) (lf 1153030365653811212) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 99517413499013) (lf 8855148807692109463576) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 98967723868206) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130533259848810532) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 1153052356020912142) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1044949469739221012) (lf 1138823)) (node (lf 31338833174537) (lf 7084369463003828371480) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504451858498) (lf 8265105211006091182126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 1071947981182058534) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 878288798956634136) (lf 8781478932684030279718) (lf 1006739467)) (node (lf 16107700398) (lf 8855247889082935050268) (lf 16107700398) (lf 16107700398)) (node (lf 114912724082829) (lf 8265042170506912530496) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 1108015261108060268) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 83418980840614172431630340) (lf 548904) (lf 1153055658179723332) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 7527136360068471586846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 747672307484549128) (lf 118211661586583) (lf 118211661586583)) (node (lf 974963) (lf 1153035862943596552) (lf 974963) (lf 974963))) (node (node (lf 4093878293) (lf 1135019269370642508) (lf 4093878293) (lf 4093878293)) (node (lf 12953559213) (lf 15033172008) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 1130537656418992142) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 7305586271203111387150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 8560181045397803286550) (lf 4630618117)) (node (lf 15772000427) (lf 7896161310237346398232) (lf 15772000427) (lf 15772000427)) (node (lf 5436416071) (lf 7822320306140008218676) (lf 5436416071) (lf 5436416071)) (node (lf 62129453998121) (lf 1130534360702631992) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217805837) (lf 878307490923020316) (lf 9076870032243798425638) (lf 42334217805837)) (node (lf 64324987412501) (lf 7896125283639350624284) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 117661166649416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192074449) (lf 7305541231908302716936) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615582834823) (lf 810743601377476654) (lf 9076861048134287851600) (lf 100615582834823)) (node (lf 3825639465) (lf 7896161313535881281566) (lf 3825639465) (lf 3825639465)) (node (lf 794709) (lf 1130534357481406472) (lf 794709) (lf 794709)) (node (lf 7986815033) (lf 1044912086343385100) (lf 7986815033) (lf 7986815033))) (node (node (lf 253981) (lf 1135023665269669972) (lf 253981) (lf 253981)) (node (lf 516151) (lf 7822230229749414133804) (lf 516151) (lf 516151)) (node (lf 843877) (lf 138005084798996) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 7231952417295469838350) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 7674674287159932289060) (lf 1543626759)) (node (lf 11611185293) (lf 7895918118056491204636) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 8265105214304626065460) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 140754334285892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 89620801191966) (lf 9002947957855609290808) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 9298167905236374257692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 7896161338824648720460) (lf 123159329734856) (lf 123159329734856)) (node (lf 1990771) (lf 1098953083653881864) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 1008913531129298998) (lf 9076897092324469669996) (lf 1253401)) (node (lf 516147) (lf 1008901980485435432) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1130512367516958732) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1153012773467504652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 7895909108658213191704) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 7896125292435443646508) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 747687700647411739) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 8781587005880947834894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3375485) (lf 9002947946860493013028) (lf 1122313)) (node (lf 11745452175) (lf 6715389547731715719196) (lf 11745452175) (lf 11745452175)) (node (lf 15772262603) (lf 7896125297933001785398) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 1130534362313244752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663561) (lf 963877533244899358) (lf 1153056756886061112) (lf 663561)) (node (lf 93696104730989123407757334) (lf 8855211861385427648542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 138553498501216) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 8560117987306438590472) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 13422362691) (lf 3825410057) (lf 3825410057)) (node (lf 1400987) (lf 918839882200645672) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1130494775464869902) (lf 6241820701) (lf 6241820701)) (node (lf 141303419248833) (lf 1153035863212032012) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1026919682161262724) (lf 10200875032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 7084369475098456277038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1098968479434702884) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 882795691481792532) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1062977062656868372) (lf 1204363)) (node (lf 57728185999397) (lf 7896071238244798824472) (lf 57728185999397) (lf 57728185999397)) (node (lf 127008023060679) (lf 7527091336166825705524) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 1107976778201088038) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 13087473688) (lf 7305793449980110340134) (lf 11476770955)) (node (lf 7717953587) (lf 100066027552796) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 116561118134336) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436235950) (lf 1130537662861443182) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 47832447049751) (lf 131952334995496) (lf 9002947965552190685254) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 9298023791147809767454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 1130504670667014152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 1153049057083326472) (lf 7986667575) (lf 7986667575))) (node (node (lf 120956816408716) (lf 15033172035) (lf 120956816408716) (lf 120956816408716)) (node (lf 12685058205) (lf 1080980466318344232) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 90170355646484) (lf 15101321375) (lf 15101321375)) (node (lf 3178761) (lf 6789140487533087719438) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9076734915458884042774) (lf 9463472261)) (node (lf 1417261) (lf 8855446045267516456984) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 7822338320538517733428) (lf 4899528713) (lf 4899528713)) (node (lf 132506789388489) (lf 891820488761327684) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049477) (lf 10469531676) (lf 7674728341350577111096) (lf 95118293049477)) (node (lf 64324987297813) (lf 116558702215196) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 7896161336625625464904) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194321) (lf 8781280757807751200776) (lf 16175194321) (lf 16175194321))) (node (node (lf 118208171532435) (lf 11677491246) (lf 9076897076931306881104) (lf 118208171532435)) (node (lf 3825541145) (lf 8855401012569777553438) (lf 3825541145) (lf 3825541145)) (node (lf 794649) (lf 1130538755527983112) (lf 794649) (lf 794649)) (node (lf 958521) (lf 6789140486433576091660) (lf 958521) (lf 958521))) (node (node (lf 6509813785) (lf 1135024762163740739) (lf 6509813785) (lf 6509813785)) (node (lf 12953575607) (lf 7527091331768779194412) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 747682760361295894) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 9076626824669780443150) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3309933) (lf 9076626836764408348708) (lf 4764917767)) (node (lf 103915460010125) (lf 810733698323644444) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 9298239976024551850036) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 1062958374113345606) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95668115988618) (lf 864780749256523806) (lf 8781695115361749106744) (lf 95668115988618)) (node (lf 1098981675520925860) (lf 864777994169024542) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5839167571) (lf 8265105227498765598796) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 7305649318299359805448) (lf 16443662515) (lf 16443662515))) (node (node (lf 204823) (lf 12885450816) (lf 1153056760912593012) (lf 204823)) (node (lf 1564861) (lf 12080021544) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 8560117989505461846028) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368227) (lf 711652306692849688) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 123156845821996) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 891802896575283236) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 8781695092272004923406) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899151881) (lf 3473789) (lf 8781695104366632828964) (lf 4899151881)) (node (lf 12819226767) (lf 8264916049926136627228) (lf 12819226767) (lf 12819226767)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1062977065811017832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 9002902928456405270596) (lf 12013723795)) (node (lf 105015777091751) (lf 7895990176750040891422) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154714497220) (lf 9298239993616737894484) (lf 134154714497220) (lf 134154714497220)) (node (lf 134706483601589) (lf 7305793433487435923464) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12349284502) (lf 1080973869248479299) (lf 12349284502) (lf 12349284502)) (node (lf 1548349) (lf 918844280247222312) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1130511268139532302) (lf 15101305045) (lf 15101305045)) (node (lf 1157563658807279808) (lf 9076842996352382992396) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88859811084653856798556166) (lf 94568200896536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 105564793733166) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 828753601303609382) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 1044926379994693652) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1062950674377408532) (lf 548871)) (node (lf 1035927981531652258) (lf 95667712540696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840311429) (lf 117659421818926) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572078723204) (lf 3408255) (lf 1153051257985663012) (lf 83572078723204)) (node (lf 12953444525) (lf 8264925057125391384604) (lf 12953444525) (lf 12953444525)) (node (lf 59928551661581) (lf 9298113876334496874550) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1108013062084804712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004497941) (lf 95668450738216) (lf 9002947964452679057476) (lf 29139004497941)) (node (lf 100617327796375) (lf 7896017198347805163550) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054807) (lf 1130480481410842632) (lf 6376054807) (lf 6376054807)) (node (lf 1135041812513980628) (lf 7674737322161552801800) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 253979) (lf 954875276826345507) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1135017065582231592) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1044920335231418382) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 1153051256375050252) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3342663) (lf 140753863868436) (lf 1089541)) (node (lf 10920940896786378424328) (lf 112160387203096) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8486466154191170060422) (lf 7527136372163099492404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 1130512370469748792) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 89620666974236) (lf 8707908129171172032550) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 105563585773596) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 7896161332227578953792) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 140754334679156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546408279848181766) (lf 900827139401121836) (lf 1153049061244076102) (lf 84023517546408279848181766)) (node (lf 3825655861) (lf 8855355976573503766558) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 936833943771676680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 6051171644292049518604) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 34636696838159) (lf 16912769148) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 1135039055815114792) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 138001997414420) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457297) (lf 8781388847497343172622) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 7305658340891777351716) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 6420178592157042720796) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7047028805) (lf 116560312827956) (lf 7047028805) (lf 7047028805)) (node (lf 131957033582792) (lf 1062957274601717828) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 918828891447050372) (lf 963877533110681628) (lf 7674737348549831868472) (lf 918828891447050372)) (node (lf 101716973740197) (lf 7896161312436369653788) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965257) (lf 8855446071655795523656) (lf 7583965257) (lf 7583965257)) (node (lf 17248952557) (lf 1152999579059339272) (lf 17248952557) (lf 17248952557))) (node (node (lf 118209782145159) (lf 13087703092) (lf 1153051262549065832) (lf 118209782145159)) (node (lf 106115288703129) (lf 900814488306286632) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 137998104690700) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 9076536751577721241612) (lf 2056427) (lf 2056427))) (node (node (lf 6509797401) (lf 702645107438092312) (lf 6509797401) (lf 6509797401)) (node (lf 12819226783) (lf 7822284272944942678060) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1044920335768289302) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 1153029266276384782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 9076680879959936892964) (lf 13355786375)) (node (lf 61026049777679) (lf 954848888546983964) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 8265006136212335362102) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 1107994370387132486) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435940877) (lf 10603749406) (lf 9003074058645175894072) (lf 5435940877)) (node (lf 65424633258023) (lf 1080950779504033822) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157))) (node (node (lf 204821) (lf 963875879145463872) (lf 204821) (lf 204821)) (node (lf 1564851) (lf 918834384642424872) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1107970729880502284) (lf 1663131) (lf 1663131)) (node (lf 210014640652350) (lf 1153022669072302092) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88255274378863047984037892) (lf 7822131139562495524888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 8855446056262632734764) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1153051256509267982) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1107993268392067092) (lf 1204357)) (node (lf 31338833174565) (lf 7379508360984463310872) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 7896161322331974303790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663))) (node (node (lf 109961364447366) (lf 3539327) (lf 7674674288259443916838) (lf 109961364447366)) (node (lf 12886327468) (lf 7822230220953321111580) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939109294114947084) (lf 9298167919530025418806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130534364192292972) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 112155286634531) (lf 1153049061109858372) (lf 46732801187861)) (node (lf 135802505322663) (lf 7896026205547059920926) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 137997836255240) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 1153030365385375752) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269899) (lf 1080976068271767619) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 1080976068271767592) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1071941932995690510) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 1153056753933271052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 8560117995003019984918) (lf 4630585349)) (node (lf 7181033515) (lf 123155503644696) (lf 7181033515) (lf 7181033515)) (node (lf 4899528773) (lf 8855301945472603127860) (lf 4899528773) (lf 4899528773)) (node (lf 7047258185) (lf 1062950677531951160) (lf 7047258185) (lf 7047258185))) (node (node (lf 3020136461) (lf 878301993364799516) (lf 1153049059096592422) (lf 3020136461)) (node (lf 31339638579237) (lf 109961632350236) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 112163608428616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792527921232) (lf 6124949611188743929864) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 87421443301511) (lf 963864884028997667) (lf 9076843033735778336848) (lf 87421443301511)) (node (lf 3825655833) (lf 123155906297886) (lf 3825655833) (lf 3825655833)) (node (lf 794711) (lf 1062934733338279944) (lf 794711) (lf 794711)) (node (lf 7986913385) (lf 8781289767206029213708) (lf 7986913385) (lf 7986913385))) (node (node (lf 999903581552459926) (lf 963886879429279828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532543) (lf 7084360466799689891884) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 129752774836244) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293461) (lf 6789149494732342476814) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 9002758795676143108132) (lf 1543577607)) (node (lf 11611234445) (lf 7526983236581629083676) (lf 11611234445) (lf 11611234445)) (node (lf 5436416009) (lf 7896161325630509187124) (lf 5436416009) (lf 5436416009)) (node (lf 15906726091) (lf 1130537660042870852) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 8560226100085774745656) (lf 1171471)) (node (lf 134702859493557) (lf 8265105201110486532124) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178579145) (lf 123158993305676) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145169) (lf 828737101985120264) (lf 16175145169) (lf 16175145169))) (node (node (lf 7896026202252887867526) (lf 1135014320561684532) (lf 1153055660595642472) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 1080958476085461032) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643)) (node (lf 1711436585662906428) (lf 8707610877302113878028) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 794649) (lf 7084252369413516525592) (lf 794649) (lf 794649)) (node (lf 141300197744825) (lf 8265042159511796252716) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 1130537656955863062) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 9002902898769591320590) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 8560226089090658467876) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 1134992876326158364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044945627757707400) (lf 7896107283534492270646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 1130531063778312272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 106505) (lf 963857187447529502) (lf 1153052358839484472) (lf 106505)) (node (lf 93696104730989123407855654) (lf 94568603549726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 131955757547606) (lf 7852433477) (lf 7852433477)) (node (lf 8389566549) (lf 1153012773199069192) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410057) (lf 1080969471201927232) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 1008906378532012072) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 698140415144149006) (lf 6510321693) (lf 6510321693)) (node (lf 141304224686305) (lf 8560226075896518934540) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 810742502000967812) (lf 9297870665461944008728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 7822230230848925761582) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1071946881670430756) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 1153056754067488782) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1062963868517138452) (lf 1204359)) (node (lf 57728185999399) (lf 100065759117336) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 8855401021365870575662) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1130534359494672422) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 783715955561054232) (lf 9002839861568947552294) (lf 2885804043)) (node (lf 16107700396) (lf 9297969746852769595420) (lf 16107700396) (lf 16107700396)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 1130538762238869612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 83418980840616371656237060) (lf 1597480) (lf 1153056757691367492) (lf 83418980840616371656237060)) (node (lf 9076653869361651925142) (lf 105563719991326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 747682759421771784) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896983) (lf 8707908112678497615880) (lf 7986896983) (lf 7986896983))) (node (node (lf 6241361941) (lf 14227767363) (lf 6241361941) (lf 6241361941)) (node (lf 12953559197) (lf 16107044904) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1107970730014720014) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 8781325797102559870990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 9002902903167637831702) (lf 2483200005)) (node (lf 11745452171) (lf 8265096191712208519192) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 8265042163909842763828) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 1130537659237564472) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293049483) (lf 900827138327379996) (lf 9076897053841562697766) (lf 95118293049483)) (node (lf 31339638464533) (lf 8265060165114212745244) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194345) (lf 7674476113383164837896) (lf 16175194345) (lf 16175194345))) (node (node (lf 118207768879239) (lf 819750800632234030) (lf 1153051260938453072) (lf 118207768879239)) (node (lf 3825639449) (lf 8265096195010743402526) (lf 3825639449) (lf 3825639449)) (node (lf 696393) (lf 1098963530357309448) (lf 696393) (lf 696393)) (node (lf 974905) (lf 1062926485121302540) (lf 974905) (lf 974905))) (node (node (lf 4362330141) (lf 1135023667417153620) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 135250333057044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 7305739393590442262542) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 8560118002699601379364) (lf 2617368583)) (node (lf 15906218149) (lf 8264852999531353325596) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 8855401024664405458996) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1130517868967493702) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 774708756708950046) (lf 9076734934150581715000) (lf 783713206178758790)) (node (lf 1098981675520925874) (lf 9298239962830412316700) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 131955422757064) (lf 8265096220299510841420) (lf 131955422757064) (lf 131955422757064)) (node (lf 7986913395) (lf 6789077433839769534472) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910037) (lf 918839888039215168) (lf 1153055660864077932) (lf 1677910037)) (node (lf 516139) (lf 819754091852234792) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 936833944040112140) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 7231952416195958210572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 8264843990133075312664) (lf 352291) (lf 352291)) (node (lf 17248559293) (lf 8265060173910305767468) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 747687708499165220) (lf 1876069) (lf 1876069)) (node (lf 3375401) (lf 9076734911060837531662) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2751537159) (lf 3391869) (lf 9076734923155465437220) (lf 2751537159)) (node (lf 12819226791) (lf 7527046286976412385308) (lf 12819226791) (lf 12819226791)) (node (lf 13758980235) (lf 8265060179407863906358) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 1130537660848177232) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225023080049508360) (lf 1008895937332641822) (lf 7674737355146901635140) (lf 1225023080049508360)) (node (lf 101717107957927) (lf 9297933719155262193694) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 9298122900026426048596) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329169461) (lf 8707691939896383438856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462601) (lf 13423370312) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 12885426216) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 828747553117241358) (lf 8389369933) (lf 8389369933)) (node (lf 141304157569248) (lf 8707908114877520871436) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 8412526040113556504708) (lf 1008889885857480728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 100067235512366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1107975678689460260) (lf 15906676933) (lf 15906676933)) (node (lf 3473719) (lf 936838887815544852) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 1099005860212703252) (lf 1335435)) (node (lf 57727112224777) (lf 8265006119719660945432) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 7822239241346715402292) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1130538757541249062) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 1080947480969371672) (lf 8560172046994641551398) (lf 13624254603)) (node (lf 12282405043) (lf 7822239228152575868956) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 117660629778496) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1108016360619688046) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84022336846697872777953286) (lf 131954482479144) (lf 9076734941847163109446) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 882790748243132424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896951) (lf 9076861008551869251592) (lf 7986896951) (lf 7986896951))) (node (node (lf 120958896808090) (lf 15033983072) (lf 120958896808090) (lf 120958896808090)) (node (lf 16980091061) (lf 1135023662652096552) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 91269867290644) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 7231862345302922264590) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 8707908120375079010326) (lf 11074084997)) (node (lf 59926403964965) (lf 9298167903037351002136) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 7896125296833490157620) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 1130512371275055172) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 13087506460) (lf 8560172056890246201400) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 117658213859356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 8265096218100487585864) (lf 5436448841) (lf 5436448841)) (node (lf 141303419347177) (lf 1152998479547695112) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782145171) (lf 13087653934) (lf 1153055658985029712) (lf 118209782145171)) (node (lf 94298575369917379513745432) (lf 8855446048566051340318) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 598041) (lf 140747891343368) (lf 598041) (lf 598041)) (node (lf 860217) (lf 7231862344203410636812) (lf 860217) (lf 860217))) (node (node (lf 532511) (lf 1135024766928781398) (lf 532511) (lf 532511)) (node (lf 12953575599) (lf 7896026213243641315372) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1153022669206519822) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 1153022670682914852) (lf 4765048839)) (node (lf 130303739076749) (lf 819740897712603164) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 7527136373262611120182) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 1130533262130511942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95668115988614) (lf 878307491057238046) (lf 9003056044246666379320) (lf 95668115988614)) (node (lf 1499191) (lf 10603528222) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 8855401037858544992332) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 7674584199774221926408) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 13087801408) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 954862082686615592) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 8707691942095406694412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 6346391613663047041048) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 138550008840236) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1130512369127571492) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 9003056021156922195982) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899282953) (lf 3506557) (lf 9003056033251550101540) (lf 4899282953)) (node (lf 16040452239) (lf 8855211860285916020764) (lf 16040452239) (lf 16040452239)) (node (lf 59928551710733) (lf 131953610063926) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1130533264412213352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 9076689904751377694788) (lf 14161207443)) (node (lf 135802505339063) (lf 8264925058224903012382) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 8855446079352376918102) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 7674728314962298044424) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101165338640520) (lf 1080973874818842696) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575925) (lf 13422362664) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 891797947900542990) (lf 15101305037) (lf 15101305037)) (node (lf 141303352131776) (lf 1153049057351761932) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88859811120682653817520134) (lf 7822194189957278826520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 109962840309806) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1130504672680280102) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 882806686598234132) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 1098979471933243412) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 8264925054926368129048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 123156980039726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 936839992360697894) (lf 7986864231) (lf 7986864231))) (node (node (lf 900803497552822404) (lf 3441023) (lf 9076897052742051069988) (lf 900803497552822404)) (node (lf 16174669997) (lf 9297942725255005323292) (lf 16174669997) (lf 16174669997)) (node (lf 100344827939109294114947140) (lf 8265105215404137693238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368015970476) (lf 1130538761970434152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46731190542357) (lf 100066497314856) (lf 8707908145663846449220) (lf 46731190542357)) (node (lf 135801968418983) (lf 8264952079822667284510) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667591) (lf 698136016694919176) (lf 7986667591) (lf 7986667591)) (node (lf 1135041812513980596) (lf 8560181037701221892104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286299) (lf 954875276826345539) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 13690830888) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1130531059349127182) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 9076870017950147264524) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3375437) (lf 7305649325995941199894) (lf 872488965)) (node (lf 1400875) (lf 8265060162915189489688) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 105565196386356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 1130517868027969592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 783715955829489692) (lf 8781695105466144456742) (lf 1155085)) (node (lf 16308920467) (lf 7822284264148849655836) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 8265096213702441074752) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 140754334695542) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87421443301523) (lf 918841537910636588) (lf 9076861042636729712710) (lf 87421443301523)) (node (lf 35737953558569) (lf 9298077834343338311710) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272597) (lf 1130517864806744072) (lf 6510272597) (lf 6510272597)) (node (lf 135805928128694) (lf 6124958620587021942796) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86441664369572064459407374) (lf 16912449603) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 138002668584980) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178773) (lf 9002749776382260445198) (lf 3178773) (lf 3178773)))) (node (node (node (lf 882795696314450053) (lf 3195235) (lf 7674593222366639472676) (lf 882795696314450053)) (node (lf 11068532865973856059404) (lf 6641539521041959993372) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 4899512329) (lf 117659824472116) (lf 4899512329) (lf 4899512329)) (node (lf 131957033566408) (lf 1130533261996294212) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 918828892453707914) (lf 1008895937198424092) (lf 8560181064089500958776) (lf 918828892453707914)) (node (lf 134702591025331) (lf 8265096193911231774748) (lf 134702591025331) (lf 134702591025331)) (node (lf 7584096337) (lf 9298167929425630068808) (lf 7584096337) (lf 7584096337)) (node (lf 16175177937) (lf 675614712372822024) (lf 16175177937) (lf 16175177937))) (node (node (lf 6715326495144419672198) (lf 954862087988478004) (lf 9076870068527682142312) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 918828887084204072) (lf 105565532897460) (lf 105565532897460)) (node (lf 778267) (lf 738675560435449868) (lf 778267) (lf 778267)) (node (lf 2072701) (lf 1153011673955860492) (lf 2072701) (lf 2072701))) (node (node (lf 532509) (lf 6346382606463792283672) (lf 532509) (lf 532509)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1130531059885998102) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7674737325460087685134) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 7674737337554715590692) (lf 10134610055)) (node (lf 11142112669538808283150) (lf 963856087935942684) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249747652) (lf 8855301946572114755638) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057873101) (lf 1130538759688732742) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 122889) (lf 13087522846) (lf 9076861034940148318264) (lf 122889)) (node (lf 34638307581975) (lf 1134993975837786142) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309182611) (lf 131955623329876) (lf 16309182611) (lf 16309182611)) (node (lf 8389566579) (lf 8560036922513145774088) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759285257) (lf 963877535526600768) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 12214255656) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1130538755796418572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 210014640521278) (lf 8560172032700990390284) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88255274414891845003001860) (lf 7895918115857467949080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 9298167914032467279916) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1130531060825522212) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 9003083042754686468110) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1044943972181000212) (lf 1335429)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 8265096203806836424750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 109961364447364) (lf 702645109250031640) (lf 8560118003799113007142) (lf 109961364447364)) (node (lf 16107552940) (lf 7896017197248293535772) (lf 16107552940) (lf 16107552940)) (node (lf 100344827939109294114897932) (lf 7527172407557188288576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211047) (lf 1099008061853302892) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980732527781374738436) (lf 112163272884264) (lf 9076861041537218084932) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 8264961087021922041886) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 698140414741495816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041811574325428) (lf 8560226073697495678984) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1286173) (lf 1080976073842098252) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 1135019264605519912) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1130534357884059662) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 738668406630416398) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 7305793441184017317910) (lf 1409392645)) (node (lf 11745468587) (lf 131951596797976) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 9298023803242437673012) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1130533261190987832) (lf 7584161865) (lf 7584161865))) (node (node (lf 5167620109) (lf 864780749122306076) (lf 9076861025044543668262) (lf 5167620109)) (node (lf 31339638579221) (lf 112160655638556) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117504253868195217548) (lf 8265060189303468556360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107241) (lf 6789032397843495747592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985504407) (lf 1080971124496269356) (lf 8781713142954398154832) (lf 100615985504407)) (node (lf 35737953542185) (lf 131951999451166) (lf 35737953542185) (lf 35737953542185)) (node (lf 712777) (lf 1130533257969762312) (lf 712777) (lf 712777)) (node (lf 974965) (lf 1152999579327774732) (lf 974965) (lf 974965))) (node (node (lf 999903581552459918) (lf 963886881576763476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668560) (lf 138004547862548) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162391) (lf 9002758783581515202574) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 1153012775078117412) (lf 2617319431)) (node (lf 15906218155) (lf 86871887822876) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 8265096207105371308084) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1107993270875504708) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154370575) (lf 1134992876326379548) (lf 8707800052675719594040) (lf 3154370575)) (node (lf 134702591025317) (lf 8855401011470265925660) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 131955086458956) (lf 132506252353741) (lf 132506252353741)) (node (lf 17248952529) (lf 1044909887320129544) (lf 17248952529) (lf 17248952529))) (node (node (lf 7896026205551489900678) (lf 12214362166) (lf 1153056760107286632) (lf 7896026205551489900678)) (node (lf 516157) (lf 1135001672419213352) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 828747552983023628) (lf 1810635) (lf 1810635)) (node (lf 1711436585126035516) (lf 9002758782482003574796) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 794689) (lf 7526974227183351070744) (lf 794689) (lf 794689)) (node (lf 17248559295) (lf 112161729380396) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 1107970730551590934) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 9076689875064563744782) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 8707800041680603316260) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 6420241642551826022428) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476249747592) (lf 8265042165009354391606) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104396091621) (lf 1062963871671484496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435924489) (lf 963859941058854942) (lf 9076897063737167347768) (lf 5435924489)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 138552827412566) (lf 5704818709) (lf 5704818709)) (node (lf 8389566517) (lf 7305739390291907379208) (lf 8389566517) (lf 8389566517))) (node (node (lf 204809) (lf 918844280247222307) (lf 204809) (lf 204809)) (node (lf 1466523) (lf 1080963973643681832) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 738675560569667598) (lf 6241820749) (lf 6241820749)) (node (lf 141304224686273) (lf 8707800028486463782924) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1026919682631049378) (lf 810731499300388888) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943860034904130) (lf 7896017207143898185774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 1130534359360454692) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 828744798566531092) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1098992666072973332) (lf 1335431)) (node (lf 57727112241161) (lf 8264961083723387158552) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 9298167915131978907694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1098969578946330662) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 878307490654584856) (lf 9076626837863919976486) (lf 5033287691)) (node (lf 1466419) (lf 7084369465202851627036) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 7822338327135587500096) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 140754334613612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 116561319460904) (lf 8560226107782356140102) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7822284265248361283614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1130494775062216712) (lf 135804653068487) (lf 135804653068487)) (node (lf 974935) (lf 9003056017858387312648) (lf 974935) (lf 974935))) (node (node (lf 85837127663780156267462668) (lf 14362001475) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 963886874261880872) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 140747891392526) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 9076473702282449567758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 8560226081394077073430) (lf 4630683653)) (node (lf 15772016811) (lf 9298113859841822457880) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 8855337974269622157364) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 1130538758749208632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112710479093899) (lf 918841536836894748) (lf 1153056755678101542) (lf 112710479093899)) (node (lf 64325255864357) (lf 8855355975473992138780) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 131954818023496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419363537) (lf 8559919828922833928200) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782161559) (lf 864786796906020910) (lf 9076870055333542608976) (lf 118209782161559)) (node (lf 4362543145) (lf 8855392005370522796062) (lf 4362543145) (lf 4362543145)) (node (lf 696345) (lf 1130537656016338952) (lf 696345) (lf 696345)) (node (lf 958569) (lf 1098955282677137420) (lf 958569) (lf 958569))) (node (node (lf 6509813789) (lf 1080981565829988419) (lf 6509813789) (lf 6509813789)) (node (lf 516143) (lf 8855247897879028072492) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 17181925396) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8560117990604973473806) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 8707691955289546227748) (lf 4764852231)) (node (lf 12684992653) (lf 8855148809891132719132) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 8855446060660679245876) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930667) (lf 1044943975603830854) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86871016292486) (lf 783715955963707422) (lf 1153035866164822072) (lf 86871016292486)) (node (lf 1098979476296319140) (lf 810734797835272222) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 131956429430988) (lf 8855392030659290234956) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577896691) (lf 6125057697579801018376) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910037) (lf 918839882200670272) (lf 1153056760375722092) (lf 1677910037)) (node (lf 417835) (lf 900818886352863272) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130517865075179532) (lf 1827019) (lf 1827019)) (node (lf 139104664527037) (lf 7305739392490930634764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 417827) (lf 8855139800492854706200) (lf 417827) (lf 417827)) (node (lf 17248559289) (lf 116559775957036) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 828752501791981604) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 1153035863346249742) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2751537157) (lf 3416479) (lf 1153035864822644772) (lf 2751537157)) (node (lf 11745419407) (lf 94568469331996) (lf 11745419407) (lf 11745419407)) (node (lf 15772246155) (lf 116560447045686) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091565) (lf 1130538760359821392) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 1080950779504255006) (lf 8560181070686570725444) (lf 1204243)) (node (lf 101717107957911) (lf 7527055295275178770462) (lf 101717107957911) (lf 101717107957911)) (node (lf 120960574963908) (lf 8855446078252865290324) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104664576213) (lf 9002839845076273135624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165338640520) (lf 954873085252239432) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056347) (lf 1008911876090232872) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 1130504671069667342) (lf 6241755165) (lf 6241755165)) (node (lf 141304157569216) (lf 8781695091172493295628) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 140748495478820) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 1044925280483049492) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597579) (lf 3227975) (lf 1108013059601661972) (lf 1597579)) (node (lf 57728185999369) (lf 9298023787849274884120) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 7896026217641687826484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 140748629696550) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 734173611149213724) (lf 8560181054193896308774) (lf 11476787339)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 130306960662733) (lf 123158187999296) (lf 130306960662733) (lf 130306960662733)) (node (lf 1974385) (lf 1130538762373087342) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 138551552344104) (lf 8707908146763358076998) (lf 84023517438318590189256710)) (node (lf 35737953558581) (lf 112160789856286) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 1130511267736879112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 9076870015751124008968) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282651873420) (lf 16107462768) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1080981565829988392) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 137999849668628) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 7305649321597894688782) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 9076843001849941131286) (lf 13221568645)) (node (lf 59926403915789) (lf 9298239960631389061144) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416069) (lf 8265060178308352278580) (lf 5436416069) (lf 5436416069)) (node (lf 131957033582820) (lf 1130517868833275972) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552966797) (lf 954848888547205148) (lf 9002893914660080746552) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 123155772080156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 8855392028460266979400) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 8707502788712033533960) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985488007) (lf 1008901984982138926) (lf 1153056758496673872) (lf 100615985488007)) (node (lf 106115288719541) (lf 9298167906335885885470) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792315561036808216) (lf 140754333794312) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1693418338862825528) (lf 7674584201973245181964) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 794655) (lf 1135039055815114819) (lf 794655) (lf 794655)) (node (lf 12953575583) (lf 8264961094718503436332) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 891797948437413910) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 7305793436785970806798) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 7305793448880598712356) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 864776894657396764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 105565330604086) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 1071965573368102982) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 918823944785068062) (lf 9076843020541638803512) (lf 783713206178758790)) (node (lf 31339772698647) (lf 954849988058611742) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 8855446073854818779212) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 8560027915313891016712) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910025) (lf 954868685058244672) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 1008905279020367912) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 8781478918390379118604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 7896161321232462676012) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 936838887815544859) (lf 7852630117) (lf 7852630117)) (node (lf 3440941) (lf 9076842997451894620174) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 9076843009546522525732) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 7084333436405832597532) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 138550679928886) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1130534363923857512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161436819) (lf 1135014319085289502) (lf 1153030369411907652) (lf 14161436819)) (node (lf 101717107859607) (lf 7527082316872943042590) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184283844) (lf 9298167937122211463254) (lf 134155184283844) (lf 134155184283844)) (node (lf 139104664461493) (lf 8560172030501967134728) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12349284488) (lf 1135017070347386952) (lf 12349284488) (lf 12349284488)) (node (lf 4362575917) (lf 954873077803057192) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1130512367651176462) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 8781713105571002810380) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 8264916047727113371672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 112161863598126) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 891813885987192852) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p30465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27aa59ec1b9039a2cf2911d2230382275c0d989eaa4fb06e458a527b8d22458a910c69113d3130c8b1488d81b208c404c825e901b0f8c2bd857d081d16c691089e88b5f16c42a585ae900722341ac880d100549e61779277910e1fce43687f2a4eb0f8c2fc91e1081d27a693989d5036627a2939c1b9038229524f0d27324ea073c0df89e0a4eb49cc4f481bd143949ce0dc81cd03962c62938c7250e460c3c28e526f86061472936c3030e49067e0c3819ea4d70ef434a521fa43e27360e781cd03922732934c59b0b51270e93481cb037a071c4e15269a4d227340d989e0a4d306e40e08a4aa4cf02640615265831a061c061526389be1b8a930c09901ad497e0ee8231004549763978d34a4b7184c349525985c207f292bc0170ba549563089250a4a709e430f8696a4a30f7420a524f8e6e1cf4877524d8c3a1a4a925c3dd00ba105a924c29d06f1491e0ed861f0ba5491634c879aa48721c43ce52418d32213a91fc0150036035a91ec6ed1b652cde56481b3166d48ee3708378a473174c3a186dd0acd48de56881b3167921ae309863e87530ea41e447918f2221aa91ac56b0e910fce1ed83f288270f74209523390de206a918c5530aca12ba5b1c2e116c548be0e881e49fdf05840ac816d1fdd1b663a186d8a45b0b1c1bc522b87b6176c22083f2a453093c1bc46d98db2159a913c2b50bba00d40f340cb826216740d840c7818e002c065517b878645ea912c58307f212ba3b1c6fd0dee174a2a0c7170ec5123e1c686610e9d06b60c481ac8917122c2a0848ea2c715d432d9162a447275c0dc8a56a44307340e481bf1385487e90f89d5038e287290fc1c103962aa23afc5890ebd48760ec803d0bf60b3c0f9408f811e0024046521b80c2023290cc4e50042005428f851d0c42108a3c2c0070f0a1e0a90bc09d0926031290ac06f07ca1464213c621084d484e2f78406a42317740f247ad83b60bfc10447898f121eb2907c6cd08b21912906c1db0c32081a905c6cb241317b431f52078c421b5c1818728854b0a941bc512d8e62425a855c73d0e6a42aa86ac29d06253f7e7ef90cd0e6243527efc73d0e6a44b27ddd2071fbe1cf47dd52078e6a1cc47db47f790ba1fda902c3e303b20114011520389ba159a900c8710f5147fe6c78d8d0acd47f62fe8045081547ee4208816a3f31b3414947c390e21f0a8fbc6d70e5147d622c87c98c2e47ba3c6c78d0f9102960c680a4a3e709d41388378906f217441b51f18142035a210c3e5084147be1f28422a3d70f948f551ed859217ec36d870c8adb15e42b68be68c97192c34951eb8c4a108a8f4c6230411479e26585a8a3cb0e7c8f051e38b921c1a8f0c5870339477e2c184f6a3bb18848edc3e5084d47661f28625084d46a60c391a88417076c312820aa3af15f426584aea2ef061c8bb51d5902a474e42e87aa90b3219c42c51d18dae1c128e7c57d095d47363a0875ea39721c440851c78c4a08228e2c85910ce204a3eec8770fb932de0c38cb6a353162c8bbc395033d45ae40b88410f8d32e64088871106902fe2c580be8f6f16d43db880e996f16348e34bcb902221c4428478f8312063406b41af899e132c2d184b922ee1e3c65b857d035e1dc406e81af17fa1a441db8cb9238a45ac5e580bf155a0f5c3228b7d236e07043188a2121b645ec1958c6aa2d708a432e916a835f1ddc64891a9031232440d681af00ce036404c91c72393071c55651c78746067a8e2c0cd019e459c58e51c18dde0e243a651ad872a06723c7c57d099646b43c783d52381470e3188b7ca383067455651bfa3721aa28dec7ed10da21e28ddc61b231a1c92323c5b70e49191632285b70c8d46362e185c90d2522062db85b90d2521d630d87248f1f132c8d687710f1e0e3c65c4799910218c43cc885f0d551e3e8d684cb099e1dc465b84b9050a2df43188cb9231a2f2c43a865d0f1e218435651b99102220c42f4863a316197443d86a90f271e4c431518b8716462a8dbc1b3163946d61d991b3864a45fa8d8d15d10e546be442915f23330e1c8cc51ad899e132c2be8777235a071c64851ad955a46ae1d1819ca35306f458e51a786da0a0a8d2c1dd03be0de28d1c0fb0045468623a8566a33f1d041d0867f0ec1467631886aaa337017c044800b01ad46662bc86ef0e99465e8c183c8a32b034c0d7519381fa06b23f5c8770fd546461f383e90acd45868b086aca31f1974123518d99722f2c8c5c579231319743a75187845e0e641bc518586621bbc1e4874b2307457c4045181873606728bfc29905dd45f62bc874ca2f7062409781ac8f9717e4206469b8f821a6643787ca81bb1a642e0869a81b7036c00980dca2ef132c1e7917722f306f46485177899645dc1e18b1ca2ef132c2679177196d202e44683c90f2f1e5c4055177899631ac26583cf22ee45e41e28b1ca2f30e9464883290792201c3cc8881074a2ff4422c6910e321d923c0c781108a16d28bbc57d099645dc5568381192145de1ad819ca2eb04cc0be517384da45c644487e990ca1fa28b7c5970ed145b61de8776a2d71aa48b4c26d10be1f9644187e4a2cf06240d7516589ba13e28b1c6a90e9e4586430915f90ee21d2445c05f01ad1ee644187b88f7f222c42187bea2bb220c44047b790de211205fc187017e0e7c0cf47958f2a1eda0cec1870339) (ReplayFast.packedGroup 6 0x419c02885b30c2a4cc483785df20e61b5c7fa86d324da40a28d1c27306f11ede2ea93248da7142407c930925a9145e83392e300a201fc28b87a32676411a28bc05105f34bec03f407780ee145a0aec6490cc901de0ae8077261e411c0e982f90c2e4cac83086d320ea183c0738fa10132036483a827d20e24c941ed85ed0bd641cc83786d50a4619243db46d382ba0be49959061261e411c109905300ea01cc998906f261a205c420884b0fa24b5c978932b20c20f6c30b81d3250a098413e90710c161b4c0ff82dd06961ca428c817885f3057498790470426414c03c807500e6378c6f0906701ce3e8404c82f920ea211c81490770d960f5c3229341052a0a4c23485c50b8e093612b824d04f6010c8d148478c220f740e982e90a1a4b444118821108221743e887b103fe049417ec26103424a0a17cc09920ce084c82980730c2a4cc483782f926820bf414480d885fb084c82983030c2a4c14993827b05fa211a9a0c63f0c8a17bc23448479bc637849798846a64f4a0c098872685f3185430883dd03a640a417c8509264d211e991829485fb1b7c39242f98132378c6f082dd05f20bf4979884707a20de413980d8908f185430883dd03a6211a982c21320a60d2c16e834d053a18441ee81d31bc6378430a933105fa41bc9798847851a09840ff87cd0fa621c44028847104a1b4c9828416a6130684930415d82ba013c0259341208d145e0768f3e82bb057483385170c2e0f940169308a6833e8499fc27724194c762e285c700450576971815d20ea014498790470c1a039c0768fa11e7e026498e933d82de01fa98ec1d30f4221043e881fb262f098406c52efa5de208a987d20d04ee4b5e0738fa082bb18540ae86978bd64cba288c01b001a03020aec15d208e013c34b90670a22145e0b7930f00fd14461f286151bc63784012802d25ae41842f78455084a102c2888517094f129c24b8566a5ef17bc98e469782ba411c027906f0d2e1cae0b792e300fd1a5e3d0869710820b7498b415d8c2a378c6f081db02ba419c103820926560c04183830f20c2414c81483db005a05cc026807f0f3a21c4408872b0a460fd483984eb0bda1b5c382839d23e505760ed861500a2082416e8301061e414c814815d267a01fc000850902461ec442e882125ed4cf602887a32677201441292f7a5ee41c499cc60924a14c46995863f20c21784988906ea66f04dc0be533580a24be2999c6db06f10c36183830d06f148a643888470b691d5e34086850eae48a2998c5eb0c2a4cbe360863ea65b076c104532b8c2e11542f78642a6534c8c3225327882e207443888470da61c92992c63f26471b2c83b5321a5e20d2a97dc7a3100a209492a46d38b761b4c31f85b50d6a4bea98fc5eb0c7d49660e9804f0c1e496298ec4550c794c6e1808208a6330f6c01683f4a62f1f4498046af8d5e192a98ad2df0d014c4e36b87530e094c4635e9076a61f1e7443888110f921154830930d87b600b41fa84ef1fe94c2e11b8378a613418422a8422a487490c4085307805a148a395c02d07ea148c27590730bda1caa982c5010e454c0e36b8722a603074c30881fca5ff18643d646978c2a18440e983dd0f3a1e8c3d0869710e2201442086b5108e20943e8907125fe192436985b4a5ff0f740e9861103fa105c16e85010e511a5e30881d307ba1e743d187a110e220144208847104a1f4420b81fb0a02098434b52fd90464bbc0fd46978e52172436986970b6a4bee3249070a5f30f743068507082d4bde13c920ca5eb140439352f384ae09341bc52f187ae41da977c8410fa14bb60a98ff50a1203e496a52eb8aae12b2974c7a3100a209492852e7a466213a972c30320e94b8e0148ff4a5c31a0c96fc5c90e09148e1ed85e509da0fd2290c5210aaa148a96ec07123d54b6e26e851ea5b313bc1fa47cb87c61f2a96bc02b004e3cfa96ac3dd082e047c969d2c310414b46306850d082d0c6642087a0862f0c5c1b28318a59f00ec94052cd80a6068c08f52cb8bda190a913c1d1244d4b2638282a10d154b160e992c4a58f00340048146829300240a4524583a6084c0fd924500fd4b16302805903f9107e1f2841ea58721743d842db80d6108a16bc2db06ba0b5a960c57b257f16642d451c780e2471a95ec1310b3a147a95dc58709f12eb62658708829f053c617838d1759053e1c1837d06fe2ee20a5c14f002a052a387c1d9008207b2384c57b0b511a2e38785bb0e111a1e34585b90d0d4ae62bf84d1256f1db42d652b58aea02c42478661048e4ace43d87e190ca1f82654c6ef0de632a2958ca2f09862892957c7770b5d4ab62fe81f4a5534aa4955c1c1039a2afa954c9d1039228b2953c09901814a9636b8706a5471b5c950c5f90e0d4a7e2bf8776a53b02c47b7529b87820c42868c5d100453ee68688fb8a347468c1bc512ba51644ac7ad4fb99f6e1cdc7dc50d18e7a1cec7ee50cfa19a434435090cea5334a1c94bc1cf252b073450c5293839a4a460df89e2a51f131c2618ccca51b02c455a528b8e7a1cec7bc512b8e6e3d820f2d28b22561cec866403183a200c411f81e4a5171cf439b90d2a5131b5c43a5287993e072c516528581320362941c09901a94a0604c80c4a4ff1d043bc51938ab20de2395c6d70e151c9e39385c30e552cf60c491930acd27ae59e8a3b037e)) (q (ReplayFast.packedGroup 6 0x1a3c5c78b000d378e3a985f325c1377e0c3920a90bb015c99c483d8b0249a240bc05d2601200621d933485b70f9416d47b183b24ab22f1c74324c500c62f180308f5f017492a40cb8312032a3afc7410ebd1eb610d92268f570f8c909476180da1eb2080c18b02011b8e3a186e28473077411c420783b6081a102c1db040911e61f384788333061c0cc419b830e066a0fac1d903e907ce0ec81f283df07640f741f183b207c2101c1db040510261f18408881f0f8c20746538e8a194a3aec7410eb91d6e3a0875a8eb31d043ac442587ca1092154c1df055113a61f484e883db07640f641ab831206aa0d8c189036106a60c481a88e571d043b04505871e45f2205c3e30815101e1f184068a0701b439544278c421ec217ec06d25fd0b9e034933e841701c410542e387c647f2166c589233d047602b805d1f31024624e840a811b008c2e2820680ef01dc83382cd00ba411c046809100c2047402b8fa1010a002c0cac27701b1064e26e851a823b024404681751079043e0938022812f05d490d4077812201dc39e87310e6e414c83a90730a32481a04ac06303b609dc1034091907a0234048887126350246814815b2052411c03b8059059a02346f1845720c20f6c214806507ca18140e98ddf1fea03e42778de1006e205c4078815108221bc42e87d10efe1ebc3d5800725c6043c0488f3f032a064c04a8fa1012e0474174842720e9047602c81d303fe0bf408e40978a02047c0d080d6812b01640d192cd012e025408e85050a060b8c173854906b2200441f47a1888a1e8276ec62123dd378e02c82cd011a01948f780770c424c426f0c0370f4121d630e91ee9003210c400487180c6044a3e9c8050fa50d361eb834c9037153428d481188ea12ca166c07720ce180c0468de31bc23fd441e84390e621cdc83a907320ee206c408817520524bb493683d703423e841a3805f059a0b1c438827b234521c606a828d25060a4c04f88558d8a097a40dc0770872180c1ee82dd060640a428487f925a6105a408c3d706951ea630d87228f0b490431b472b83b60c3c8f44415a5ce18da054c7851039023603b8edd011a085c82380a900ee3b740468217208e087c8298113262108260ed8209040e0bd48f9411383b64c12046cedd00ee114476e8113208e013c39584151dba140403b87310e6e41d483990770a3240a40468ff482271cac8e3883c811b057c36b807700524c3c04680f90f3a1e8c16e8871100a21d440887a910aa41c430087a120c2044c83785d70d4218da089c5f926261d4c27592a30556044a3d0c3db0bb64b62395c4150a023b7403b906707ba180c0288417103621bc3cd872a882b20f476e80770e621cdc83a9073264e411c302804f0f4240a418191f70c42419c1ee8ff5082a4c3a3d0c0770e6241d439b9073264e411c027872b00ee4c9c82386050f461e844028841104a1f4496282dd23ee1884833930d87ba4c32993c623060247da992c27725094c8e03891d887eb0f6c1fa41fd83a607f2990c39d06f14bf60e9933904ca4bf220ac7a3100a209420a531ba62201da41ec83d00ed0236026930f011a1fe2984c1db2611471e03b81db238e0c04988c73120e94c3e014816900fd4c362848416907b1cf482948318a9220c4436883ca6130bfc8e353058c464c6a97dc6230e454bc63a98680a0db490c03f47f981f2055c09147b187ca01bc28c84248f3f185c211c3e500ca108a369c6b50c8101de836807708524ca227fc8830ff20d62046c7b110ba1e7a03bc07709fe01ac7d08065011913fe03b804920da419c1ee86d309fe0184031805f2052411c7d0861124da142420b882110ba1ec40d1815b024a0b7499052d78c2a190c2dd87248f0703e40ab84ef006e044a27fd06d00ee3b7427f806725ad13fe83384ff208e18440e986d307ba01248148509082e208c42087d10f0641d417481ff20ee09841eb86cb05251e0e30a9323268113fe76e80a980d24b5a046c0e71db901de83680771dba4b4403b8edd20da419c1ee86d325e202340428463001a009401d90611fea3cfc27780a925fe1e0c823805d0c22105c40e8871102213fc1f883f520e611ec24285d520de1b0431f85c10d021d4c83b40a980ee3b7483686d325e23fd4046846320c240a40ab80a8a5e341b403b8edd0da6054c0ba92fb0112118c97852fb80ee3b7483686d302ea054c01f92f181524182972c6d70e494b461f2861708ba108a419c1db238d13fe012803f0a46418227dc4fb0a9a13fa3c1c5010a0e4b940a640a980ee3b7483383dd2052016c28492d103a6184420b881d10e220443c187a910660214012803b1fea3cfc07c84ef000e043c05483f0906714241ee805b082e206c4378833103a21c43d492ed1fea03e401b84ef021e06dc29f52e3806603e42778191021d4b4683390290a12016c83683dd208e076c30c820905ba0c0483a92d1104221743d8812301f23fd2206c3e3081949b60d192ec8da71b4c829520b8b0e066a423c6150c7d1ede2ae85570a351b4e39a873b20ea41dc83985b38c2a482a28bc03709de03e41fa8123101e093643787ae80ef41b403b824d0c2e1754988424d82de419c028807700e6378c6f08517261e411c109905301ce03b47d08f3f013216cc83a88470f6e40a42e285c720ee1b2c1eb864505260a5412684688b67) (ReplayFast.packedGroup 6 0x450c22e912709de207c1fa45178f8a439c3c4842900be0b9c04a82772286189410185db224e0b7417f904100b60f6c81085090a2d1f16055805f1d2a3a4c3e29083007a1e348a18215215e025413b85b7040607c40f9829d04a2092c1bc83c301b51e3601e878908ca17c489981f104a63e921fbc3f710291e26055805f0112009401e803b210640847c185e90f121e3487387c5843608348a182e7215d1e3604b904109de21b48ea83f48f13017c2229143087e10b489991f5224d02ae02f90210f1a450c17390af208e443c01b84ef1092002c01e803b21063e0c2f49029011e054c05590e7056a079c3e283f7a3a6064408a40ab8bd213bc01b83db03a6025c82080f900b221b43d3878923a61dfc3e38815245e02ac1fb502980be10a422e83f52052449a424c05f011210a44245047807e118c044478d80be12847c1873d21ce1e348878819807e022423080f122651e3681084a11f0600bc83a844509de176c4168849233e206401e869f0f1a455c841922f07ae08ec14a484980be21248a182e7215e022422e8465224e411c04c8f25101e40848e3c03709de0fc41fa847b0bd24b3c1299082a0eb17fc3028095215d21262508849208f3e9489948499092449c02f845b011121264248603208e48cc986904102ea3e72814cf25101d16ce39c91528943471c25091332052026401d805f011210a498d90830bba41d488783e308ae449c3018637109e48cc792930d215e41040ed82770b66080a83ad31b2106017c01d80890852471c2509133205241d498990af0bfe025298dc05f0076022421491c7094244cc04c8253018a07c42db83fb012a443c83a90aea38f026401d91c72106094c38780c501824c5e1cd93118b160672250c09900764c448e3908304a61c3c06280c1073612840ce51c780be08448e3531180be00ec9888088a62700e42ee863710a2472c3e183f3245e11ec11d92cea623026402f845b08c2449c88790471e4a471e99290aea08f203c823502980be40a283ac6051f4a41d4814918ea0eb21448e59047905a4082814c6a522a209f49424fa581e23e0a7cec73d21cd3e4610882152106439c7c7d21d0e6e454a79fc605042e07ea158c79d0f361f0c34c81e7245e07ec0fe8385056208a41d787870fe20bba25bc04f042e4c3a258c4b10a9e12da792c61100ba1a6498b81fa85030a0481445b3804604e406a4413a38e44b208ec11d00c649c420991d91f3d104e938811d00c601dc2098f251f22142413a85a1165633ac2d981bd0b5e3e6c1eb8c9c9e4b05d42d98f9a882749c408e80631e7e10a403b8085004a00fc01d8f9d1e4a3e3c24090471f4a182427783f1101e48cc209930d0a0e41d47c8530d80b64c32982c7e10ff54c0614e82d0a5ff188c10352fd8e2e28aa8fbc1a30a1a2caa830c5c10d013e8e2aa84f69437220443546af8c261aba4f3c58b2359207e40792330f5d04769388f991e7e01dc2d092fd1f3e04742d98f9b103e41847c8850902b628e42d7921307ae279c0de8a1a903f18442148153010605d47c88f8f0a12105c40f8821105e4b0c41b87f90a7e0b7417484eb09de13c47d48f9d1f4e118c2fc91f71f46103c30d847b1f4a1a9426445b38e7a1cec39a8fa31f4e3ea42d98faaa5fb3cfc22e80651f461cc48ee8fa8a45711fc915506180c2212c83052ef8d6a21aa976c261051d4b9e1eb8294a5c706444e242f785ee0532970c61d23b54b662bd84f6882b49443528414a5ab15f4256512d806644b2969c5e507e94b361ad831aa58b185432151e9877e06a279fd21124e23e7c8f48f910a123cfc65952b5853e04028c6c71720b53cfe03b92711e7e10cc7cf4f3f80ca3cfc8c64bf5980a046c5fa52ad80c60222939c615260549c60758076a4db00ec04452638b16066a92ac4f70aba12ba922c5570b5149060319046a44f066c2c58408a437102c20485f909f1484e2cd81aaa4230194210520b80ca3cfa903c03f011109d60d482750786080a8fec475014937766ed8ddd0acd001e9618006a3d301dc839803b20c1471e5e5918ea33f463c2ed803710a2472c1fa51958c0649428c7c5db0c6d46362258fa2a2fb4bbc40b512d890248aa829d0530f5d41de2fa840aa0eb140c7d4507380c20222838c6cb0c891ea68c687a8a0df166c8b350678b02066a830c0eb01e23c92829c8250fa607ea823c2792053187c1034ff5a3a6001a7d0c62508493cfe30b84248eaf17cc3ab451782ae145a6f0c62324e1220e02d92d490ef013c922486f8c124bf2436c16525c5219e1c692b490cb1cf4896484d871a463a048c3e30121212e01d80849093017c04246d38c261b4a421c1d1242121060e692728a83164c2a041e983a207a20f3c1d103cd065e0c1819687df0f6c1f743f187b60fc21fbc3db07ed069e0c281a683ff074c0ff441787ba105a0fdc1d303f520fe1e2919488330f7420c482d888a37823ffc8430ffd2016421882c8f1720143c547a3900a1e8a411c841104520ae432882a8fb321943ec47a590ca1e923f6c86d0fd91f5e43687d68ffb21dc3fe478790ee1e1a414c8771051152644185488fdf220c3f7482f90ce20ba3bfc86f0efd16d642685b49077212c2da4839909216d22a4c8390a911ffe41f85488ffb20ec2a443598ffa0d623fdc7ff06b11e1e3fd8358800f1e1c003477f8efe))) (q (q (ReplayFast.packedGroup 6 0xa3a02cc0071e3a016417d411f859e07ca07bc0450819016602c9143000e3c7422880071e3a03dc0258fe3009e42bc024932481ef4c4c02c914301ee420c2ee820922a218040ca80071e3a01fc3ce83190f86214c421863704761a7c8ab92e71f3903de0ca80071e3a408407b8fe300964c3c07b81571fc503de810804103b208243d1912707ca01648a18195000e3c7404c806b004603dc93081a120523c9403f879b0d3209342d985010276047c8204f25800e3c74026804f208242bc09d91d88b6701ac0038f1d01b2476c13086250b653a5600380e71e39055e0038f1d0096010402c914322a21e6c34c8157215e27c61328f3e8413001c78e802b005a420c88785fd04a608222d9cf3f215d055e02c91431d2a3a4c12981f102ae17ec2d990e68f4745440038f1d00a201648a1860124a2001c78e8051032a20943d1933d000e3c740149020882b180420a486f8bde117c048c0430121179e15b85e68ca701bc3e445e78bce079a17dc0ed1f05016602c92071f05095e3668644824711cc32940ab853a0c5202cc0071e3a0164012802b20ea420a02cd2cb26261b34437819522a2001c78e80ab215e182c02c879b00fe10a409191270c2e0b6c3208fe30be2099484191c703f501668a8860b05f6439c96586cd10de065434c805903f641041308265051e3f8c129825700ce2232055d2cb26261b34437819522a2001c78e82e71fc627c403f879b2466217405549f188521912437c0071e3a013c02590af05ce3f8a17dd2cb05f64c4c0ca9151000e3c74810802910de27c422c912700a21824974807e90df001c78e902100524b2c3669313032a45440bc920f0c8a0bf48938429215e0144437807f1fc61e6c04c80671e494c4e003816f1e39471e0038f1d00561f4418c807f0852048c8e391268247001c78e81230862010c88751c7800e3c7430b82db238d414e1309052a5a3001c0798f1ca597001c78e924181e644ca13dc61708aa4b2a104c0071e3a009401581f1210506560038f1d1d2a3a4c13d8009032a450c9038f830082420c1078219215e439c30c82e704123f8c1e88257248203a489952418d9a0a52903c00701da3c72814c00702d23c720cac0090016001c78e8217043a42bc84180411f06001c78e80e1032a3f8a13dd02904f63e0a17dc429000e3c7432282fb0d9a449c21b913285f7001c78e932b241e443c221913285eb1894103427b800e3c7474a8e9301de44cc0708fe304f6450c10b821f043a42bc873908300d209dc101820705ea0bec2db81f303e20b2c8fcc24b06f109ee0038f1d1d2a3a4c17390af041e084c84190e70be207cc0f8825104960b141bc827b079647e2091c0071e3a10a421b8431024540a60038f1d2052420c10790af043a450c0038f1d05ce471e0738fe2a053001c78e920721ce40a48578217238d481e0038f1d043e471e8a1907584a63e3a814ce951d26055e0ab825303e21c3c2db85b9058a08248f98013040a08e417d837882af0b2c0ab405980b20b7c0fe4ff58bf607ca7d2c54b0a3d3e460958100811701840ba808a9f1f17c40f847898af613dc20cc5550b51096e27783f482af096c0f64123a266443c2f78090806b17f40f94007806a42bc0318007024612848878445085a450c055d20f224d001e0558fe308323e0c0ab8035215e018c250910f204210647c1802f01563f8c9209151000e449c42e881d239613bc3d083f52286175430c84650d9a1902250c03f08c2022220cc0ab1fc600d4857924122a2001c893885d103a472c031902100760224091846508c2450c416910e83a317f40f84123815612848994007806a42bc03180ab1fc6001c7c1803b0112116c0759132800f00d4857883305ba018c81080ab1fc6024c017841908b63e84044808f0a0200fc01e8153026e443c841904107b6074402980f9000e048a20cc0ab1fc6055e0729132806b106481080352286055c0309047221e00dc277878908ca117489991270f5e20748e583f507e217542f4848121063e0c01e881f84a607c23c4c15700c202ac40f8fe282af00d48a190410f1240840ab80f9083202ac7f1861110db14240d18882806b3e4401a40a981f2024c01780a88f5b01840ba808481530f74054930c806b3e740558fe32042106401a8f8f210500d63028055006a17747d287ad1086439c11d886d109e1a640fd826104ca0a3c8a886b922ad21b631b869f10da0a527d2c6050f821f0c34c885103f618dc130869f0e7a0a4c873886d87ae455a424c03d03d910662148419228610e42229127221e01949034419885202ac7f18419221e10b48938065103f022401d80e31f05206601b83db01f23fd43c14419903244cc366842901563f8c02a81d3204200fc2f790470122190403280611f0617fc8939041012600bc1ee80f90a121e2c4128418903310a4225843322861e7c89347c58d9e455a3c6c06508ba02223c4d1270a2f019496844a181d63f8a055c05f0156443c8239143094220647c140ab80be1e2421487c521ce145c85780ab010a05d48109041103e20743c6881523a621b47c184a122861174893861126191e3681084ef006e1e24214882d07ea450c2f4878d2105207e3e290e700be02ac0428175208240843c48429239648048e3886d1f0502ae28b90af0f1210a40558025007a420c81085e90422) (ReplayFast.packedGroup 6 0x3bc69640df84ee037a9f8c0e527e236229f2c18b031a4f925a4cb8714c602cc5a453fb80da0bfc10153f9823e13e29fbc19114c54fd670782171cf54fce2eb82170c6d037e0c6818900d2037a9f8c05f0f1d4fbe2bc838f0e9d4fb69ec80651c75355671d917885eb01c417a4d4180e2189498491db0226147a692cd411aaa03840728d249aab340c0748d549a83341c6a080ef1b0119062f58640a7d72c340678bf69c7738ec22293ea9c7738ec21c8e40a7d710b472b53e98b7a16fc01153d98bea00fc23093d8a7cf062c0c683e3007e008a9f2c1d9007a008a0b3c167056a28329f1d2c50a3d478e8f18682a7c3186431f469b8d3607ea9efc051082d4f761f183e508d94f6e1808724a1a3062c0c685cf21a14f6624d840aa7ab014410c93d4a7af084c9eac17300fd4c760c5818d26394f4e38c81fca7a306248bc4df38e5e37ca68ecd1d008a00fc6884d1d9a3a00f46ec4a4b839e292a9e7c2cf03dd199e33386710ba5050609d814100451bfe26e84f68df31be437f85d2a79b0f0c2ce814303594f2e2e185b70e154f2623884690c2e476a9e3c3c3025e06a29e2c59d026206aa9e1c59d026206b2124c0bd033d091612483510489292e0e481bf14954f068808f0f0862445a9dfc6ef22a94ef61d1875ca6ef16349bb51bda5920b42161d1bd05854eee2c691aaa7730e6c0cc536d8b2a4db29dbc1af09a94ed609a817ca36f16048c05179a36e45e458e53818dde0e3432e874b10f221ec3f687e127011ef614c87bca72715fc9c953b3899e16ba9d8c299064a033c3de42058c4608129d7c56b2381219e1148866a753139408051b7963a46dc9d453ad877a0a3a9d5c1e3066618c41eb9054a75306fc65a51b7a26646da9d3c3970ee20be29d2c7e50fb546de8db8aaca7470e5c0ce53a1872e47323dfc59707721c7c3df539f87220d141ec539d80d2080a8a4c63122913f6681e81a31fb145be1dc916ea73718c434886aaa7331fb415f53978bee07c29cac7710eba4734974c5f325d21a129c9c77123994e462ba874e90071c6414c88030ecd1efe08d876b0f7e069a9c7c6ef22b54e3627f87db04854e2e0368202a71317dc0f7534b83f20ec40c283590ff61fcc3f4934aa70f07e41335385a37a0afa9c1c57b21054e060f1824326ff0d5c15f46738cba0e348c580ad0ce54df60f785fb0bee1caa9bdc229048d4de633085750ea14dde1d191cc891f15d4247537587464782339d2b3049119a633986690ba54dce1d6934f8b264d3a430c3ad0ecd20a68df86a90a8a20a443053718b22443a9b7c59522ba4db61dc934e8cef0e8433b536b865e0f229b4c6910ed14d9e2ab84b2a6cb17d420653638706465c3a642c18dea0b029b0c597221d4d7e402848685830e2416047bd8762165408d871b034e0bbc3f987bc8cef15fc33b535d8bf2102a9adc61f04094d66914881ca2871c643b391430e7d4d5e36785a8a6ab166426a85a8a6a7138408046778eda19da9a8d19726254d3e38b8766a69b21cc8e0534b85d6068c13342c185821fb443c874ca69318c43565347996e163412c91cca68b137428e534383f20bb29a0c2990e3207e417687f3110e443a99fd24509654cf6318873ea6771a448df4f1d8b763c7299cc4d50b5d4cd619986f30c624372994c6ed0dde30ca992c58103394c863f487f48cef19dc8e65235a21e1bb4442915f24694c4e2b891c0a37f46fc3b4482990521232969c59b22f51b6636c870aa5a322148af91c0a597194423c52438ae21bb43a652418dda1412905c71922b1455e3308ad4a2a746c43a651438f22221a899c5812359449e38f8766a21f0ecc38c8766a15f0a6427f50838b3216aa83ac10d032d41b62bd85aaa04318842114805900a21f27cec5fb03dd3c762e486809d2b3d7439d8f808f8b19847c247c18be207ba3d0c58122ed0bee037842085f30eec1a183d8850317c4126c03d03e1065622e920a82b318440fd40598e161c1414e9320800f016474a827d1d2a056403580071e3a036404c82fa82b3001c78e9241049a001c78e8159210600ac0ca82810f8248bc11d80591d2a1f1417c4281a24e016474a8281215e18440038f1d009e065434c81fb04c24b44965424d82b2420c2ee914300b2175412642f984fa0a3a0acc059000e3c740ac82f9085221d4893843d086e450c89986130be21aca17cc2f92041148e016817320da148a17cc2f9224e016430e8f9d221e1e848a191570d6217c431f47a1800e3c7402c8e95050242bc0278195005300a498792430f413e760ac82f9224e016443a80450bfa11540f991430e6e454c1678f9ca08313cc96942f9a0424c4c02c8e95050242bc0038f1d009e065417c4159800e3c7474a80672082056483a42f980520be283ac0591d2a0a04857806b224e18440038f1d009e0654033904120ea450c21e93250fa207ec13080db03424ca4000850911054ca60038f1d087a013c0ca82f8a64b208c986424d849a21aa140c06905014c6e35a80dca5d3172438552cba266455c35b80dca40f0b7c0d18ad88d671acc32051d98052111c12d51c78bfa01140f85151808207c2873c3cf06f13f8e22c86529d2b3a547f140f78bfa03da83ac0590be24bba814c59d22cd3e0e1bc8f258db60aa23d1c043081116ce2fe8045081d09363589156841300b403f415784ee)) (q (ReplayFast.packedGroup 6 0x81c14280c10d0a48c42328de10a36051c436821b1bba141c6fa4b0d80c6076c0c58187031a06244e182b10106008a445c055031a0624586888b1ae92c3602a8187031a038c6a7803b11e7096406048c78d5e0a0a12ec5f704ba07c2158c18703120ac2441cde5041a382a34bc697043608546ea46979bae08446fd40558ab615840c48de902ea2c3402a81db02264f9c28f811d0d2e3e846aa469783b6062c0c3818d0312020c98e8023265a0d0c158c2b111ba071c45142b1836606f44594147830e062447981b31189047630c869680ab37a40ba855b0ac2015408e85eb08ba4f8c0ca411d961a01541f293e51bd206240a3811d0562116c936878f22f21114436cd5901c63612158d3e50316156c2a9818d031216a415891790106008c43685a11bb121b60c38189118e06cc47a42b1887e11147354147961a00fc08fc4570111047608f8dfe80ab2c343c78b0d1bd201542f581d101064c749974055961a37a40ba8153023a10a404182b127b200a42b2855b0aa6158402a8db91ade37946ee8d9b1baa03e40d185090c0a220a02ac5610aa613dc2ad851d1aba01547058dbb1c06367430180f910d901560c4814700aa084408f8dc509de068c2848b328563062c0c68467240a34b208ecde902ea156c2b0851d161a062c0c681891ada45e471d93d9240a04740a3843305612c366f48189010245e46f481750102017c0318065161a00242a9856127da38ec69693651afb487427c4d6d8312382c701843922f12c362ad85610a3a0dcc1b4836f031217ac35792c505060c6c6b68b0d1c3635c48fb8e02961b2c346be8e651cbe0994174850b17ed2c362ad85650aa615840c48d951d3a47fc174850d03462c326cac18917ea365428482e918f12fd61328bf515f135b62ad837306d20a0c2b0851d1ada36ec6df8dcb1b9e141c1328c049c1f00f40144de9830e156c2a981891b1216ac1eb89c29bb71b042f586849bb30ac403b4dc9831606349f44dad831606342e585cd004536260c381890b6134b669682b101d635766c282111ae134b603b887581d635ba158ce07042239aa0e8c6c10c89051e72b82111bb5047e6ec82111c8101566d482111b3500a612a9396804f01540e88e6f005234b422d8e5b08ca39ec301842903160624013880f24664c343988dc91d261cf40308e2d060605d40a3402780aa009c722811f1bd217a401c842904b636b2014c0291cb6014403980271c8a047c6f4803900aa10a42ad856108da0ac46e4851d02be21d403f820f1c1e0b9c0738d8890eb01540398029004e11b472d8e4508521e743cd91cb24664c1c4008e8f24e63a4a158c0e71b12019c3c740299b5a047c6f481d11cde015422c8e7b043a009c7228429005201240258874823f047c01e8d2d008203b46ae411f823e39ec0e88e6f0562009c2b0855309ee17c41b081f3059e38b439a8e930c2a1b5c31f87050d924732158c1d11cde015408f8e7b08ca34b422c8e5b004e39142f884291d1e4c1c407923310023a4c30a86cd0c7d047e932811f1a5a4874928411f804e391431481d900aa10a40c5818d023e396c1f2905300464fd402480291b59047e01380730c520154208846c815317ec08f402783a239bc9ff81d11cde01542298e5b08c234b4028845f1cf6180c214818b0ab6154c2b0818d056237a490280450bfa36b401393f5043e01a40368e2d1b12372428e811f0a1202a474784f909e226aa013c1d11cde01542308d2d1b5a05a41588de90bfa01140c6818b240a009c2298e5b00a2117c73d86030852062403f879b0d3248cc9ef930d0e6e14046e48e8f00da383c40b82dd023e05fc0a542b183a239bc02a84611a5a009c1588daca4cb1cdc74752518e7a38b2158c1d11cde01542308d2d08be39ec10e85dd08a6396c028860308520604987879b0e6e1cf439892331d1e38b474993df261a140415893271c1d015602a93d124a23624035805f27f949469328e4503a239bc92880e31ab94ffe9288d5ca7fb396c21d8d2ca4cb06248bc9265088e34b2932c05500ca10b472d51f58d9a1352745c20d0d370b7c56c4055a3ea39ec02a8e45088a4f4202ac0551a5a1a6c04448758f1e362234dc03f1a5a015602a8d5d0f1e03846c44055a3ea39ec0e88e6f031249447228055007634b4224917880ab47d473d81d11cde499472d88751d1618041f292511c8a176c0c58187031a4c74060905300460b6c11d8e0f03b236246f4805504ca00e4108869aa4cb47d473d818924ca45e2928c04324a149960e88e6f087a10bc6968e450076494624e9264a45f10c492851f583a239bc9178d2d23ea396c0c4843b22f14fc6141828ea45f15942a9926d0d9a411c25a84d483a307440758d88a0a7062c0c681db00e2008a48dc03b018507460e88de927e2357425c85650aa606340c493fd0476414c035891b01aa3914256826104fa09dc01c85e924ca3a2c707803b0c1634b4107804f0d371a6c917505383a237a43c7805f1a5a01a4707820f20a54bde13e80daa0a7396c308805d0f1e017c69684370312414c06d491ba7e2357402183e309724ff40e88de9031606340c4806b01aa008c98e827d04ee0a1c7458e0f25ee39ec10886a512354ff62b281870aa6063406380c1008612b20e8d3f11aba12e412980410aca061c2a9818d0192074425653f1a7e2) (ReplayFast.packedGroup 6 0x2ec2a585510f1e37a40114e038a964d9a119c74504660de26fac39b262e4ee40ce854b0ad21d3437288ed05ae0d946fa42e585ca09a2087c12d021d37fe02f80889bf710f48664df782fe41cc0bd42ed89ba4aea131c35704c60bb26fad16700824a026f9d317193137a60c5829f230d36d60698db49bcb37649dc4ddda50600249404dd9a2ce02646b54dd780da081a6eac70505a9373e8e286649b971b142594dc987f212c26e2d1c709f536fe19b833913e936ee279919e9b7305040d64d9b88ea35aa69ccd2517aa34e46cd432798f60c9c5c94db581a2008a59ec1ad167a05326d6c65d17a9254e14f80229233254c19389189b5334c46534d9d814202642574d9b99aa123c5f04d95846a0a0a6c8c04308e1362614b836d05da07dc14143ab87560e9c5874d7980823e3a6bac041254d35c61f18d6f87ca119a68ecd1d05b135b61bc91a50466174a6b5c1ad22ce019c06c42c587320b148fc4d65803605326acc063040535561ab82689a9f0fe42564239813e08e26a5c3f909f5351e16283789a7b2e645a58d398ae2462268ac6611a2934d61e18378903f010440f4d3187364782696c65b09864584692c65b272134761b6825e9a2b02c41234d118736067a687c3b72675342e1d99142834b10d40d24d078c0a4fca681c04f27ad2c3621d93d493e3164491a44138882104a4d5c3b726d124b6028922e91e70ccc9c048ed87360b52460c3a1268d12de22884b69117013c4f8425b806e096a17bc0fb05ed12962cb84a4892b0ecc24a415980ba0562441c5fb279d21b62239306907f00dc8204819871a4de23d8c3bf20dd1e9e1c191848f3f1cc4927478f831220fa3c2c39523c11dfe1cb93928ed316349de407180e23e82357c0450f611a5e1df93c28cff4dfc120460f8b3616aa252c3b90ecd12562c99126882b15f426785a687ef0e7c99242e5a2ba1da43b2854705ca13fa1b9c59b0ee616b21b4c12f07860c421b0c38324850bfe33f875e85e71254252856685e30bcc1a982f084f7013c79f425d88c61e7a0fdc5f32629075e155868a834b017420a41818f0a07ea0a3c01924ad03e62ed83f28127114c24d82e280ab010412e4053804e015402986c10126047407c8d11028e222c3a9816b87ae1dda0a3d3310126047407c8147041e385c3978e1a828f37cc6fa40f9a66203e4346811d04aa00a400486c106e60da43c793f081f31abc08e80930bd6384c6aa8e9d0426095471893cf0e5e3a62049c6c10bd64f8402a8d150d8217ac04988471a72497402a85eb108e34e4307855b0ac209ec32286af1a42146c2148d3100ba141c97c882519da1a443e9871903fd037e022802881271b042a9856109ee024c02a85eb0c7e170c38287531a79024e02a86c10bd6211c92e8d3880a7009c02a814702d617dc014825500824f3c012804503de0aac02980931a521cdc69a4093812636a46ac8e811c8205a427785e507ee4762049c21708a2352c6ce8e171bfe4c1c0b48d4e80a7009c0b585f704aa07bc1558147279e00a402284fb001201040f080550ab6158417f80df0226147c0298181012636146b58d911af2114407c9306830337143988dce8127024c2858e851c9e36d42ed91d901f347543c140938302061c0c4809303aa075c49688c111da0e2c0d2938c812703e46da80931ac903e607c87311b5103e604987311ab1024e02580931032390439b8e4a80a7156c2b0851f004a34746858d031a1e341c69c83db0f0613bc07c809300a6142c3d389ab0efd05ae0a3805510ea05ac694805506c2037c683436180aa0d8408987311a710d8600488f301c6340a0b5c05510ea05ac1b0800900d2220c07088f31ab10d8602a887502d6061c1b0888301c203a46ac8e6b0947096425180c685ff062c2ad8561031201b428182ff2612146c0a8416b843a015443a814702d61a5c00480431a8e03841b08d6e8d2f087402a8875028e05ac1f181db031606340118069110603844798d4682d7114443a855b0ac235040c4846d22f1051e02a816b0d2e051c58646979a321a5c694416b80aa21b40f085f700520954020802503de0aac69286c702ae34b468e8d191a16340c694816b105a353e27783f69a5b34b46a780e11ab1353e10f80e11a9d349643680df1a4921b64368d291a2a085468c4d2d9b0a087c6ba4d119a5a344468a820d1a31357636292e691e7061c0c688f29aab384c1078dec911737dc1078e1e90eb222c43a8d289107361410e8d6e90db21b44414d2d9a5a08641098dd49a5b37ec1078dd6961b38a410e8dd6828f087c0a3488b9116382c1078de49117085c10e8dd4910738a410b8dfa90eb34541088d1090db087c1098e0a8d2f086c10f8d10828f34a410c8de480ab06240a3917900aa07440ed806327ce47ac71d4641826e05ea0e8c6c10c32190202ac1471116383c02a869703a2220a0a3c88b1c1e01542ad8553028e1a5c44184650b5221b410680771b1202043c7887490db154c2ad85a91c0e3624040878f01d635c20a3c55b0aa6051c1f2845b20a616a40418d88828f051c5864361831a062413b80d4828f0da41b0805507b21b1403181870ab6154c0c481470076020c91185b10b5211943c7863110d9051e1b4836100aa0f643628e0f1116018c0ed93e70aca062c0c3855b0aa615840c68dc921a24c746d68023012a)))) (q (q (q (ReplayFast.packedGroup 6 0x23cca0f545da5660912a0fca6903662b8aa03cafd03662a12629d45f19e20efc34b939f28ca314c393940717ce31646468ba30e32078c318908b0f82453aa03c31d1dca2ed45f18593235f1bbca034ee5a8ba3122629d46528be0efc9cf83d9072a314c5f38c591dca32345d181e3283d314e1df83d9072a5194a2f939f0d2e33c48d78c2118a62ed4a338a90a35f33c41df946528be4e7c5ed865d18f62e4c0f18321221d393e8d78e4ea8cf414c8c55465a8be0d0c17c835d27e20a3aa31c11b0215518651e81b9167d281e57e81b9140d517ea2d945f189228b4698853719c9517e6788bdb19e651764798b92a8b72afc0e08a2ca6f727d40e08a6890bf28440e08a9085cb1a4432e822905ca1f6c42f937b01e21aa2a2cca850382281aa2bcaa10382285aa2ac13500be05f26dcc59d1b71507e190941e855f00ec0bb42ad83060ab41578196a8a718c469650eda1da0484439543d820a50f2a28cba103c62f929facf9d27121c3c35793f4a89f1bb462753ada75a0f62887d0e9271241722a3cf9d27121d6a18fcc49063e31ea0cdc0bd033504861c4915d0242151c887544d89c6159a91cc6212471366e2ab8d9a8f771eeca25c229070a1e1a3a8c3890ea14f5e6d68ce117ce197c6804dada7ae196c6d653d7a7ae2f9217fc3a105fd511e2c184b5288e12caa24c5f70d014cbe00e801701a91e2e3c5837884cf0d5c14b932f04cd511e1fc84d8a3bf477c95184f8a88b16e438354438de633e2857c3af215d51068cc8a3ca60b1b8427282a8a4f349e49828c2aa4f30cc41928c648dc70a6415f44e789ce1b8a08cc3b3024a1c7c08c9278a87f4f0c393476b8b8e173434942638b2633aa092c5930ed5048614c8262800704940018120a87b0424563543b87123492a1ccc070d2233c2a1bc119021550d61518314a86718140fe4cfd876e1d9c3b285930d2233f2131c71904c54e6660b8c8d108a34021acd39906b150c632a93a08dd71bac37885b4a85f185c2e95305865230820a1c3c302850abe15a82af260a0902156c385055950b632a865f0ebe2ad23dac3b707662fe23c5c4e109be0aa2156c7b30f6a13fc3f08357055a0902085c3b30e3e49e424a41038206042c3c551e38be6478a74cd3c7025e3a641b4542b8be207ca876d199160d09be34890ec84d709bc1aa826aa8534664a13d1b1269d50962f6863f0b861c1a6e4c4cd1b910b062bc810d0581508e2db8706a8434b449b0541f9eca1c3c82e541d81f60aa201ac0450069506e02f80d8a83301047fa5417803a003c06151618e324582a0ac6cb0ef9504e0a88178a8234574430424786fe091aa07d28f19e1503600980090189502e39390f2a813007c00880c0a80f2f945df9401169550161ce87012807161439554018c62342a956c03b25594ffe1958d0aa7fb100c8ef53f58b0612d42ae84fca7e7131465a53f1a78e09dc1b453e987364fa29f6d3cf007a0b429f4d151277134e62cb86310dda342a402c48b100a123a66fcd3919bd4f9e1448774a7c7171430d8d9500454f5e3308cde8e9708d405b91fc847b08f43a553d589ba4f461fc91de8e53188c39453cf85a24c940f853bd80be49829cbc5f70d051dae38f876aa6171d14985427f84fe4a6a9c9c4dd0b060fe427a53918bd618fc9c6c5c10d054e0638c8f62a6ff010416b52038b06480a9bcc00901b14a369468a7b015e2f529b4c00b1ad54d9e425803b0026030251cd34f14714a36056928ca68f1b9c3c042498b160e6c124533b8dae191c38253318162197c2b78828a65f07dc1885151a64a4544168532790e6490a992c2d10bf60b5298ed2b30ea134d614e8d349be734546f953158aea196c3a8530f8162198412248ed91da0d949cf53098dca1d2a983c2291a2915de2bb80af10510b961db87e505c9098e1d7915d0fde098c27f52e784520902941c59d036149ce3b783d8a2e71a441db9173135549961db925d8d2209b292bc3bf22cd49462c184ac9a2b0e3440c92b31a29050e2ce81430361493e31087249dcf188c3924e999d320c52772cbe7015a2b4a76bcee51dae086c773523583f20cac7d652318abe154427b482989860edc34888289cb7212c01d8e5aa45f163465b82590e5548165038537181d47e6052854f0e5536fe12982d0943b36fc5bb833b143921161d78844a3ef17142e58692a3d70efc1ec51d986560cec50b51d586ca0f628e2c013040539ee30a8e7b0e4946262ab80b5014946162a89180a2c31c5c6435143885e3c12893c29d06211236261848ca1a306b40339166a0e702ec0cc505390e6457424a5041a50a06a27d0c59d1bb13cfe01d80869ddb033c08d8f969c8b39147764e9d9c723a2410d8df89d33188c03482069d2718543924e8f80be4a12742c4e90acd3a061db934e9cf716ec31f4e6f8eea4e7a720c6910cb6130c8df91630d52163c1a8885f22ce1f947204e6b853e0de2732c7f305e1397e031932c9cb7004c0614e4f8b2626aa725c0090405082e102820b040601b42904e459dc6084478d4e1b9c363232720c0cd04d938ee1c1874c9c2f385c5b6426384c61d92716c13102f538a61a086409a971c046a54e1f8cea1d7a70dcba303f2305a70bd36115c5382e2a6851c822b017c0338178822308d41bc4001822a00040884e078a9a157425a4de987320f149dc819d016a) (ReplayFast.packedGroup 6 0x2fe62c386fe959b3f8439e8fbc81ab4cbc06a85d28bd70c242f54a3994723c4c0788ebc947303cc0768f7292331bd40868ed291db002c9bc486982ea06b2414c00b0012035a3dac03d010903560a3801f01a91d7e54881c7185517ae07d85778dbe0aa22b9c32521e108ce26b8f6e823304649dd88ed046504961d9871f024a49dc9a1426d870e09b2137c1e316ed08ce1198c9e84db15cc83a423382320e5c678826f05f209b414287b504662304142839705f2501c887941f0d221c64422888711121fcc3f4831f83f20cac6aa934285ff080c6ac82ef80da05da119c119072e09bc17c826d050a1ed417f8cf10e8206241df869711820f649cf831d046619541278379052e0c7c38c85771e4a1d742a58585035a045c17787f30fde221c4348cfd16a6303c99e86f317e115de00d8015024e03640d4431f97f22a842bb8c7484670e5c1df83d9063a0be434b8727273e23040c482850e824e843ad854b0b0a1b949e581ad22ce045c09380cd1e4a0de411982270d2a0c7c5f88c210d22482a18fc7b5063e0a6438c82ef0fea1fbc3f4886924ba4cf45a9431f97f22a846418691021a408a136c119277604641cb826f05f233c418f910f10521d7c13683bd273e507c2a3946b03c61c643189081211642142f5884684db0e5c414875f05f2443ca0382290d220ecc136485f8306061452a475f8caa50b432f875f03662c8a414ca7b03662bc218fc119072e09bc17c8cf1077e1a5c1ec831d04c60c7c2c4875d0dca2e4ca008c7a863f4a34063940f09ae3dca137c1192776516a136c84511121fa43c9826d01d61aa208cccf304de0c746788119038e0eb41c183c91012457c6928abf199a02fc98b8ee517b50486090934c84df33cc137882902310b962f9870c84df0b94137818910be0f149e18119070623b41cf80bf281e135c73c90d7234a289c48c8de9063d289e8bd8a078a960672476c1c7157d217e17280dd287204640e38abf017e503c26b91388233046464f42e582320b9464f8829837a2cb20cdc58b03350cbe19781c7037a2952197caa903662c62172c11904de0b941e293c3065e327c0e38383157e31ec675831f092a46c46fa431f875a31ec675831f0ce7202c24a432f85ca0464137917b0a96327c0e38abf27e20d740ce42eb98920cbc5c942e582320a42137c119250d09a68c183a8823333c41728393050a09bc18e8829182e0edc08c8b3f28c2165c17c8345191a2e8c9a08c5882330a1460b83b70d220c741df8ba310be323470d8269023228f41a2869718b233fc2c9934084d3305c1ab867304d104661db811905d633fa42fc343279a28f42988cfe905309bc172828519e2217c51387b5159a02fc414834511da0e248b88bf11c2e2d7a476cc5319be28e434881f913d234e45914829940e23b434884c30aea196c41489e90d52038c1a89168959b0c742d89407221e0d14348941f28d607e469c90ed14a9289e1a1833f140e16c434883b7017e23b4261865b13d246fc1c48597160d23b659181b9144d217e678826f05ca0a141df885f0f6a23b405f8acd068a1a5c3c2868b18262fc47208c3e98271c9c1c48c530e324e3a566c0bf0f6a0efc5668c1317e234c49024c13877e39045138c3f1a6214dc66a4acd817e0e245668c01287227a2566c0bf1c823332476c7b5063a23b41a286970e4e2b346108b5f17e21c640fc8691216e4d6c8ac4acd959a2fe45a98c130b2618c4643c6ef1a152b363938691159a1c6406e9158959b2a847278c8691db0efc18e945728b24dec34881f911da0d5c13487e911122112476c8ed05d716740d69167022e0334175932104d523b651681c102322b3242fc3bf06864f3419f885f017e23b45f88c3f076e3902476c38919be23b451cd453180123b61db8e41144e14c466d485f90be51641db88ed13aa14c456648ed838251048d88a3884df0b94142839319e20f641df83bb04de2cfc60b8e1b0d2234e2137c39307b20eec1df8365050a23b413780bf0f0a45c469e8e1717e236fc9dc4e178d2207e469c8b071c2e2c8a69ecb5f16a62e645c593b90ae234f28b8cc2117f231d470bd3b90aea34f632d80a7105109bea0f9407221e0cac1374d39819e45bc8b8826a91db0a141c983d9077e0eec1c488ed017e314c66f832104de300432d90e904b2066266fcb5324422e2a629cbf9244231d2476d41f280e443c190826f83f209bc9ad909885cb33c4a2f8c5305ca0c741a1834511da2cfc5d18c8d18b206cc2cb863115a6342c3c2944291db23b45788bb50b2e46ba476c38d11da1e1466f88f318422c1c69c8c4e99bf385c8d88d3c91db507c479946a85cb314ca2f8cf105ca2f9c59f81b307722b4c1ca82f907b20ef460b86910452033c13686738fd222249cc42e598a633c41728af103660ee42cb8a7b072a1e141ec8be1077a2eac34880cf13562214444915f0fd24c4c1368bb506a24c5c4f48cde85cb314ca2f8cf128ca19cc17283bd273e0f64583839528d10b9632e838d28da0e543c283d906ca4cc41728bf1277223b416880a726120784a2e533198422fe46419317266231d2a36c38d280e0b94887caa103662c3a339d46519e2197462982ab051e0ef41ec8395283e078c887867306422a82a32cc5328be0eec17c939f072a5194a35cb0728d306cc5485465a8be0be41ca8cf118a6)) (q (ReplayFast.packedGroup 6 0x383c001803d0852158c2a881f104a612cc171946f1cb241c473440038852023c00280030092215c72c4049907201840028dc100c638141b5837100920c7410a82df06222d9a001c4390005012600284290aa2157ca3694751afa03da001c83906d6017c2ac80610362018c024800506ea15443a088571b0e38346e393d304c20a0c35d80031c560d148c087770b560cba001c61102a60b7c0ff87cf2586068c00153d39b8e38346c3836b0ab206c43a283710abe4f4c35d86950526186c1a2831b1d0e1494715850d05c24faa9e9cdc71c1a361c1b58559036239fc13281a315f1215e2148256907300f421480888e5b390c2158e6c867b112c2198e58800b10a419e902300090cf6a51942f0852114472182e3067a19962b1855101be513c259433d88a250bca518e430ab20f940ec85510e8a158c1bb85fd24723a1c3128e0d006a0cf43978e82867b0aac1678dab1c5605a4109833c8c5b1b3c3ba40a98e661cb47118c531c99024e32486a10cc90016a178d2b0c5a50bc69594950126528c68f94690ab20f940ec85510e8a158c1bb85fd247234ec3128d17085217fca178d2b28fe215c34c8635000a4f4a049c1d92946347c2fe86251a2e074ca34861d1a6615641f285510e8a158c1bb92391a7617fc2148045285e34ac2258d27012651fc69788590c9220e436a8d3701521ccc68d547fa8d2187469982e308f6471c11d942f1a56024c697947f02b9528e222942f088e34ac2149022a85f07642f8942ea9431d1430e86bb0d25527e35b8e68a93b1cf471ac7371c6936ee7158e231c6a36843538dbaa93700b491546258e8a1d0c1f28624a5f71d0c97d4e1d87ca1d142b183770ab215440ec87311c3a48e42fd87371c31493e3a1924ea93310bc41f549798a634daa4ac44b1a4d524e39b8e4ca9231cdc7314c538e861d0462952f58f3648cc97a924aa91f1d0c3a08e670e5a398c629c2cf18a552363a187230e4a140416e917ca9171c5c753517da2fa492aa44c6c91a7d50be3a2874307ca50baa43c47b290b01041299280a72f1b1c9cb54838e8a158c1bb85590aa2394471e83e524711fde24283f2867b49643e787f705c21d0419e83c71d1252063678776a72f1d143a09396a49b1d14926547f8e8a1d0434f86a11a5e4e5e12a939684131124104547d8e2e2fdaa3dce53086234fa4a8c71712a151e6a3c8d1f087638f2a3cc42d088e348a749c7431d2551de28e8726a8eb10e471254739cee1ccc713432f94960cbaa38ce390e663a9aa37d46f086a110471e546f9caa10bc71f546d8872111471e527f8b5249faa35c5b70e4551a63a2874303b20f8c2fe85d287df177c276847f07dd181630186051c0938de39e87311c6d51962ed85d91c99518607b84cb0b65503e1cb940ea83f15eca0f4fe180c63f82a2fc395033106063028180a8bb06b48bc54598b360efc0d640038a12000a70bc02d0bc20fd267ece1719f950661679418a8af515ca2c8f0ca8b70ad415b902489e313c45ae5459888e43faa2bc42d08763c0aa29c2dd0d32205aa28c05f010d513e12991c69af3094c6bc524b8c22492a869c07721a6400615d900083d300e40f44c57a8a2315aa21c485047e2ec2a20c1c914ad50de2cc9344a22344448aa5431a66249b2a16c58309e942c68749085041a42c2888c4ed22212d3e32f8b4ea83f13d42aa85aa8eb70e5c3ad4db9877e36e2a07c7710eb94e662bd9164a72b0a64a1b538f853a0d0416a4e1f872e1dbc70f537b8c2e107a335c37d0662202a091c66b024507be0f681ef001216dc996522f874248ba9bcc58709ed2c360158b0c9bd30ec46f442638b22098a9adc39523d5139e2bd860e854f0a9c273534d8afe4e5233fc3850cfd200e1d98802a30b061c8c282caa6870e343a6408d83b602329a0c5f9081d4cf607980eb1d853c4678880e71fa910960378424a663004c00480c08c4b18942e9532f8a06146a68ecd1d08114c8600d800d0189225e0e78896a613404c0c88f6c8bc7003414f93ce85430a842f14d35831234d296fc39904a60662946c3e90b9e17143928524a50f17dc34446fb89ca1bea93bc5f325be1a2292ec2d50b861c12910c5ed0be20b4a902c1cd039227128dec5ef081934760228d1c953f1c6454f51af839206fc52046f9873a1be43955183839a06fc4ed51718736010c0cc4e85853e0dc41508e84a24f4b2416b510f89ee13e4381840a948702bc5214f918bee093237dc29f1f21178e37d85e2a1db073c0e48a5e9adb0e646b6508f8df613e283ac5f5080d410e1cc91bc9a8f14ec6a3502380ca3f8601e80889dbf02c40568a4c9a8f14b42998a3285970b2c6a34ed79dbe408c7f08211043a3b5a811cedf043e085476b4fe19db2085c8214edf9dbe3f8410682191dad3f86847820f1de53b7e82a904904263b7a68ec399008634727b9c51903593296296853319493b96098851c9c9f019c034912692a746944a983789c83170c2db87049c3714cc59c4e17839e06fc56d4df5875e4d0a36bc2d50dae37569928dd49acb004c6b24897839a225a6f4c5950236069a405c3ad10164d3a6dfc5cf0b7a1c2a6aacf5b0322400a69ed1c727121c3c2584d398aa650c40294cff837a2c1a67ecb77037a2b8a66fc70f0331336e0f19058860f0c1c8f94c538bf61c1a609cc1328863162609c6ef289d) (ReplayFast.packedGroup 6 0x496c72445f780d2390c2f880491c7e1f3c00187450e86076432b8113999e32b44c186390ba501a60248e3f000a01a46bd80a91ca203946a8881f0bf6393439c8e23022635f468f82171c0109563a287410bee0952089d21d292501a6002855900d2388c10f82151a3e380402f82770f6a35648bd80da80d318a4002804908220ae468f82171c0201a40898712857300f402f84670111069634e8e4880af015c8ca4005800a368c00283630aa2069472380551aa2067c9fb41a58092001471f87cf00061d040d28b8516f619842418b4504a635420d2c0050572390c3018003009238fc208846b034a16dc2fd871d1ca21e0ca468e008f07393472188710e7236ea38ec005057224b20d2c2b9000a390c0d28713815239420d2c0050572390c2eb80491c7e1d143a181d90e26174c311861b1c02069472447138092001471f87cf121e195e241881f1aa10ae600280490f9e000c3a287430e8207642f88b7d0572195c72886150ba6247c487865b1239195e0ec8003000a17c415c93e10e321c5c8be8e0085731d143a18639122a174a002c0490f9e0f7400187450e861d040ec82b9006e1e0c2f0871d0be2001423f8b7b171e243c48683f30ba6203c2ff86130c2a18e45c686a30cae3a7c3898780800b1c742f88783057201243e7800303b200143a287430aa21d042af84fd1cea37042798dbd173a245c32d85d30c722e6a38ec783057200dc02487cf000615443a0855f0e3a17ec27e8db10c062f2c73a84f3173a2e2432d919e979748ac5e58dcc9b6339b4741847f09e62e2238ec7830bc20ae401b80490f9e0f7400187450e861d040ec8dc71b6239b423f8b8f121e24341f98b8d0cae174c40786a30bfe1a6473f8781248e186c7068e870e3a205a6d8cdc70f0601243e78db108fe1a9c5c64db18c061e0c2f082b9006e01243e783dd00061d143a1874103b2207c6d88d570d4212143fb8e73171e243c486880f0cae174c3c0861b0e2639da6e3c7830bc20ae401b804900061d0c3a0869f23a6180c31b919f10a213ac27991cb2456371a8e9c69f0f06178415c803700921f3c20880031cda3a2423f8b7b07e611ac409803d10b207c411d815d0d7239fa6d8c5e10c0618dc42891cb24561fdc6ab4783857201243e780030e8a1d0c3a087831ce217dc340869f1b6239b4301919f09d613cc6e3c7051ce91e0e5fa82b92462012420880030f0618a423384ef16fd1e0e15c923100921f3c208800301e2371c2798b7f122e119c3c187450e861d040ec80550bee356c2e986390d01095612a86889b9b180c353918e9b8f3a4402a8d629b871d143a08db10d0137063a08b7f0dda2e126decb8f0dda2e223fbc0330fed36c635e8e789a8b1af46b447838be20c0640f8d5e857301243e78da7060248c415c8b890e822e3c629923c860311fc2408daf00aa351215cc0490f9e369c15c87430e821c140248da706c60dc416a81f3007a010468680ef1a890ae61b185510e820dc42af85f70bf64c946d78db309fa11fc5c48b8f0dea2d62024cbf50572524c2af855109ea0ae418080490822000c3c18cf516fe11b401e87370c0636cc416880f24664c343d68dcc99eb13b42778db28f07527415cc3010092104400185510abe390c5fa84f51d0613b45bf846d0f0638ac741836306e236ac16a82b916b90c060248cf500062fd4741873b0e5e38ac1808e8699eb33d420887430ab2157c39b873117ea34dc75182171bc2386267acbf5009215442af84f51b62390c74187830e7638aa3c1c4ed0bca104400185590e82157c6d5825b102a474c6de851d1b8e14243c186ef19e936f601e87ac9b6300f4001860328ca1cdc7268db1261a37343d6949c9b63000c40e91cb04b636ca316c7410c591aee35d88569afb1d0c31193da82d320748e581688603390c6d5883f101e48cc18086230f5e3832180c7430e461c942808301249638322efc5df0c6d34ee5c28b7f0dea2d5a5fac5fb000924b60548e4290af1d1492945df9a7e085c71041699d4a394ca4c8db6809317c49cb86cd0c7e185400280491d221cbc00340498abe15442f8800509ea01249cb86cd10d618fc30a88570bfe4f841ee864902d239347008e510bbe074c40086d526b105a62f886cd0c7e18542ff892d02d128ce1099258925b21b44079233125905a62ac84110abe146c03987411d463a946d985070eee13bc0b48a3316cf0f5c0bf4857800639247468e9f0bc2200440e91cb04b636c2024c04904af119412b40498be252240248d370c7e18543978d3a809317c4002c7430e8248c4382400388520014001804905c651e2024c0490852215c8e3864504a61b4a42bc83900911ace30986b290731f3c2b18551272e35e425a47cf8ac61544257805509591b4e2b185510da6471c25786bf09691b4e2b185510cf21b3425940498092000c00286119a5610ec72c4049800a000c22884391a45000e002803d000650ac01a804928da3962024c005000600d401e942b03da20e402f8253009210bc6c380e31ab50126a368e4280070dac41c805f0ab201840d88063000a10a41ba83710abe000c024872d0c2217c496286d30636149414187cf0856360c7048dc317ea39ca3e7c37506d60a0c2ac81b11c0235ec6de8bf51c911cb633282e28c2351bc39640498006001402485f10bfa51bc72c4049800a))) (q (q (ReplayFast.packedGroup 6 0xcc0b98005041217dc3a281fc84131d1410481fd80d234cc30e86930d6e34fa0b9c0f90c5200cc002800300e607f4730817304f6314c73185510abe11b427a84ed293e32fa13dc0051cc201cc31480031c4a087c236949f170505ce016800500061d1434f86bb1c0a18141048e250e66399c30d869504c205cc43b4209800a314ca4841fd81f200cc0fe8c5329421cdc74d4181842e013c0c041fd81f200cca50873d1c6503e601981fd0c3e177c30080a90d4209ec27991cb0cae02a42eb80050006076432c821f0c6e213c4298699063203e472685fb0c4a520c5198e0081f3175c00187f7000600b407c847b043e05cc4168d030412012c15c8d63290a364a15cc1d90bf60ae232cce23105a368232bc0330152187c0fe85df04f613cc8e5873910da388a279c6010d42175c00181d910a218dc683821f1bfa18942fd8e3484f71cf468d41fd8c3e177c05486a10006195c428884f23961a6462984f303fa347c69b883f1a1907f662991cb000607f44458e011c3220fc6cf41fd81521a348e5827b0c0219242eb80030dd2074c10b804f03fa0b7432c46e99c0235cc3fb806b250a353213dc5d700060dd41b58261050609ec70087f7005a3534a4380f88cb3472c05485d700061cc4629924f1ca23a8c1ed8e170dd248a232bcc530152000c39887371a6e3a8c6838d7d1c31187e2ef80a90d42175c00280031c7a348c30f8657239621446838e051afa523a32bc0030fee354ca0c8e63107e369230fc02d0c021a842eb80031c4a087c8c7885110a6472c18c87f701f2354c23d94851afe012c0b682088bbf001403485df0bef1cf471245df800a4874a484265807a1a34001837506d63f846ff8e051afe0a0c1328bfc89e715642af8d40857318946cf40a9800a02a49cb8e5c82d3496c73040a9a85e02a49cb8e7c81534e5c39b8bf51d2101a622d902280af02a4a414033800a3954a178e6d0066001472a942f1cda0f943a2856306ee15642a881d90bf648e4629947280931d143a0928680671cdc73a400580921f3c00280690066015c73681691cea095415c84f31aae01040f88da72932203c9198003290a360c42e8e7311021ae473c44f380921f3c00280690066015c736816904aa0ae4738860307ba000c2ed87f723f6121473a85510e82157c6d384fd09e62f444c28cd90cb21b9c41d42b9847601a4024803300ae39b42ed80031ce20ae473986490d42094c6ab84850993373c3fb42b98066012415c82531aad0ae6019804900ae39b400284110e8a09e470482171a4e0ae40718d8282d3176c00187450bf6095440f8e711aae12143fb881310b2132411d80931ce609e47048217042a05a2264c5fb03e2220c01e8e27043e349a0b4cd27243a389a02bc04900661f3c2f88dc30be200cc034804900061d143a181d91ce2015c73986090c9205a42e986150c3239dc70484c91af2355a264c1d30bc20f743fb880f24661e0438a924a82d300cc0248e7100d217c43e7881f1aae12144c140578066012402b86b11cf1015e3a2925a80671d1401980570c261ad43494057806601a4264847f0902177c02487cf0006095435c8e7d1abe207ca4285fb1b1605a402b45df80921f3c1808d5f1102207a264c03300d201243e784c90bbe0c0473e88571c1a178400188810f5e207c40e8d5b23961fda2efc04909921f3c66780330992215c02487cf060200143a086a71c223a5c10a816b1c5d132601986b9099200cc00280490f9e10443a282791d1203ac2ef94851a9a085c15c8d048bbf0dd41b58d731a8608541298d770e1e461406344c98d3e00cc35c8e890e8a00cc13c806901ca44b48e58851099109e613c861f0d39132603485db0c06012420880031b320ae42ef40958f9e0952019c0490f9e00cc04a82551d190256264803300d2001400185e108fe0254699802d07e6203c91985f70d963a822fbcd331cfe180c10f821727be38cc70a87171afa3a7a04ac06908fe132401980490f9e158c2ac85510abe17dc04a80eb23fd025604a8e7e8bef1a7c00187450e8607642f88112899300cc02480690f9e132473f85f106023a342f08003103e35843fb880f246617c440f8d610ac615642a8855f0bee03948ff45f78be2000c1738e1500ba4be44238e9e899301a401980490f9e0c04746847f0d4e333a04ac6290092104415c4033809201a43e78033012a1c4c1808e7d0d4a333c02487cf00d2025438983010aa212046af804107e3094c0f69181018d0c063a287412891025602487cf04aa1a7c02487cf00d2104401980030e821b4404a85b7103e0c0473e8d5f090244b4656881308d620bc01e84c903e2167c1458778860301a402487cf0822000c180409580d201243e7841100060254180c47f08ce32b204ac06900921f3c20880031cfa0c046af8481225a32b4407846b2466015c3d78d8b012a3842180c0490f9e0104129928101d6362a019c7450e8607642f880330ba6260c23f8481060217dc3658e9686031d143a08681060100ce2f880030e8a1d0c3a086190cae1a043898e110f5e20748e5881f1abe00cc24083f107e613ac2f287051d211c4e23f86a3199d195e2f880030e8a1d0c0ec869f022611fc24083010bef01546a2406980921f3c3a2874100d2390c2f885f71c8e1a0435e8e528bef01a472180491c7e1d142fb869f0d46) (ReplayFast.packedGroup 6 0x39dc30a8e6c8007001401a85fd00660b3c06f800305c6024431680950da61912001c005006600d416794690006118422f84530092001422f80df0c5a0112072c5091ba1037e0018005006a00cc16780df05c6114c22f846128d20d8c2a880490e6a1cf47438dab1a5606740b6817f0c46513c7068d5b04264b8a024cda11c56346c7128e370c4637f425b82170091037e2ac8551015306bc2d540959c72011639e8e88806700142a8855f09f2518407b846108be16cc24e84cd00661d0439b87751d4900ce69580ed1ab500b60028045005a00cc06f80578e7a38ba025c457242100b60258033000a00b4231805680d31cd4743405781be39f2025c033000a513c06f8d2f01de357a022c0050972199402285b280931e6ca2992f48067012425c800528d217f400187450e860764396944f0cca00cc23186131a0a34cc24186a3022500ce25c85590aa216a400284b90cca513c02b87410eea012c0194057800a471c14584b90caa1d142ac855100d209e402b4069897200148e3828b0caa51a4034861b0da2024e2ac855124fd01a600284b90cca16cc022806928d2189c35c94711d1101a600284b90cca16cc39680490bfa0f8c3a2856306ee15642a881d92472115c0228e371a55012632a84b9000a51a48e385590aa201cc024872d051618e4237861d00af49fc368404980e612e400294690e5a19942d9804500ae1a8c034846f0c3a0122034c6130c2a3a7c39a8e3280af001425c8665289e15642a885a90065011600285fd008a15442af93f880971a9c74440498d4e1a8c73f40338e821dd46b48483199d00b625c872d000b00cc25c804900e60014a17802d08e24b72016c02d000a50bc024803309721f3c07480ef1b0e52146ad402d805a012401984b90f9e000c3a286a70bae012c70082171a0e060442782610d32015c2418d51103e52142db8d7b1116069202bc005285e0124039803309721f3c001847116f5012e019802d0d4e001402480032936472c4288d071c3900b60348033005a391c2408d5f009212e43e780e9290a362a016c04900e60014a178033097211c4002942f009200cc25c87cf00062dec12a8e7d042e4b747084005806612e43e78005005a095472e402d800a38f40168e590bb600cc25c804900e611ac1ed87cf00061d143a0847f293632c44b78b7b101e087c10b8e251c0a314c13c8e631cc219243009346805b01240028e3d005a00cc25c87cf000607642f8804b1cba178423f83f310262164049823b012a398402b869f10d50256351815c8127001471e80330096397423f8049005a000c2f083f3101e1a642f883db0e8a1d0c0ec87c11f1e00442e986150c3205cc7338e051cc628cc1678e2480af1d143a186130ba6263c3588e6880970014a17803309721f3c18086bd1cd101260248005285e348c140823b1c7a17c401984b90f9e000c3a281d904aa207c72e8d530bc211fc3fb881310b2012c34f86a302d1012e3a2874302ba398430986b5131e174a024c033000a0124691804b01e2354a025c03d006612e43e7855107e10126025804900ad01a601984b9012901261f2803309721f3c3a181d917ea1cdc3988e911d460c0402486210cd1015e025803309721f3c12a8e7c80970f9401984b90f9e1d143a185510abe076402580571c8639fc23f861d0ba617ec74184f509da12e42ac85510b52168466a405780ae39240ec87430e8a0f9430e85d30bf6524a02bc057006612e43e780eb01e2363ca428d6080af00cc23f86a703b21d0c3a283e50c3a174c2fd803309721f3c2a8855f09ea015c39b84ef1d4a1ae466b40578e6e36ca025c0330c921a8c0258d2b1a3e175c300847f00ae3414209912d101e204c42c866301ca34240348d1704ee0bd2034cd1f07b6074c10a87811a361b9ca4b4057903e17ec39b8d368097012c02b85fb292600cc25c80570bf6012c34686550ab215443a080690da252741eb85a90ef101a602b85fb006611fc351803309721f3c2af855109ea33d466b4057809600f40f88253000a076402b803d03e208ec2ac83e503b215443a2856306ee48e42eb803308fe024c42d91fb225a1cc46b3404b807a00cc35186490006390c2f0847f009607c440f823b0992356a025c5fb1d0600cc721847f0bc20f6c32484b90f9e000c2a8855f09ea13b41f78985101e012c3c0860b0c0e1cec7068e8710e238aa025c4ed0e821b9c66c4033800a00cc07c804b015239640348d2a815317c4a178d2308ca1acc1328e60809703e401980a9000a000c0258e3d1cb20f6c2f085f102d6314c6d28e63107e203c0b98e690d9218fa0b9c5ff0c26185430c8e611cce381432486d503a61e020b5c0051c4a05ac30a87351ccd05ae0028e250be202a43a2874303b2174c0b585f1000a38f441c881f121e12146a9416b8be200141098e0505ce207c6bf80e11aa5012e07c942f009605ac71582131c1a50bc17a827701ce361a0b5c033285e03e4744804f8e821b3c0b5404b81f250bc72180330152000c0258c531d06390c2a887410abe13d42768b7f173a3a2436783d717361dec32d84cb1711012e01685e1285e000c715804b1c1a013c68185230f3a3a0c8e585fb0fee096c40f8f32809750bc715800303b20bd431282770bf6361c741804b0a4503e6019800501f205cc71e8e49249a1adc729417381f2)) (q (ReplayFast.packedGroup 6 0x15c4ce83e300420234a0483e7095e152c00f86b7077e02ce1448d6a811b279c01040299136015c0e6899c8043015c4ce80c9097603242e285bd0c8603242e585bd00420064008801f04f61a243428289277600a40628089011a01dc332890b01661ac213dc27b01920f941f19119220644a42178971124a004400f80c5253909ee13d80c907d2195437386e90c5a006400886b88dd31dbc36846e784f6032400c80110e2a1ae6044866484f7032413d462d924a25c432f897c81930f8c0648d6e8b9f197c68740c983a60f941f184670b96376c064876f27421d6c2c28dbf00320a24064876f072e1b9c1f2801107c611a4042834523d6007c00c80d90dd23f5a064c6e70b9616f400c8689019235c414080770b9e0a24365920d226a428c86b820d0c59173e00c8011010a17142de83e50b9e0f8c3d68343068a1c9438384fb0a4207c435c913a81931c741f283e308d61b2c008801f019228e2396cf13041e428a38ec011003e0314a2f46e780ae1b9c4ce471592e22494330897e8e2710d42278efa8e1b070444d46e991ce033c49e46d3a362123a240c4811ee91ac67a582111ed918b6487891f0cc2240a1f4c3e900ae26721f4c1cf0da60fa40e488b287d31b4c44b862d07d24eec32b462d8da61ba431686b08dd31b4c0e789630da6149c4b344bb930612ec4ba46e78982260a369d1f70b96171436946d58b8a173c39284fda29a1cc48ad43e987c60fa427e46d385121a721f8cf030da63c320f8c1f107e11b4e2178f1a8d7706fc47f46b98e322542358c1cf0d611ade0e481bf11451ad62e285bd07ca0f8c31f84668d6706fc0e688928d6306fc46e4693853a4f3a332c3e507c619949e0842f0cd310f477e466587ca0f8c87a81fd222d198e33a93768cb30cfc1ec46578b7a173c3838d310e09192637684d7226118de38393be8c5b0f942ce8131279a4a3227ec58709f916ce1c885b28917349432d887b1056122a30fc5690c3b1bb49b146138efa0462305c32b03f2425a303c33319b518161c493508c03167477245ff8b0a13da2efc741030e16348c841f18dda07c22d9c29d067e0b52242c29d067e0eec18840b3916a25c4059892483e31bbc4a440578bee07c426880570d9616ba158c337101509e62ad85aa84cb099475d80e71e59099607680e31d81081e07180e71d7107d675f80ed1e5507c602b81d38b7a171431f41698b32146a02bc5f702d2015c1f283e308ce074c4d1895d099626a41d68383038e260c45e8d25236e21fc4a289150f2e4daa0e9c0570afe1d041f383e912ba0ac40de85670b36239a0b4c16912ea0f941f184d108cd015e0b485c50b7a0064008826500ae1dcc14582890b5e07c410384d11216022476b405784ca16f400885cf00ae16bc0e984850f62166c1df935b24ce16ac1ec857f0af609e41c983910e1a07d44e0899311a224c4057865f1d2907d62de801103ea177c1f19111210a43a4a2d8948890b015c0e984850afe16042d782790bfe006400f80d71352004400f80c30b66196c47081b3116d121600f80570b5600642d7826503a6035c2c784b90b9616f4242877f072e195434283d9050a0e945668601237e1a4449e460191f2033c4a0448583a6015c13284848b673e140718fe4890b172c2de86810b6643a439e914483a7015c2d784cb0bed015e0b483e507c6015c2be81af24d2119c8bc40578ee209940b485cb0b7a0f942e783e30d02015c233897d12fe25c432d917924d215ec38289770dda439439e914080af1dc42e585bd0d02015c0e98189030e009c24285ff91f206cc46640578ee2099402b45df8bbe263c330892e8bbf196c32e892680af172c2de868100ae16ce4d184859306196c4d4405780ae39f2132c26507e70f5c2d742658b7a0f9400885cf07c6007c1eb83d10bee11b426884cb0bbe1eb41a283430b661c9c242870b000a0fcc0ce826487e716cc00f858104cb246c1f988ad0e3209921f9c3f3015e260a1f9c5cb0b7a1a041f28f8507e63dac2838f8c8bef05a44ba45df87ca006400883e3010a11b22eec29928c516ce1f283e90a47166428e44f3877e40a224fc7410eed09e62e585bd093e09e2264c59b096f16042d5448587c60fa496c4301878a4f0a0b4c011003210a4044816884f717142de864282d30f8c1f2827b057210a42e285bd0c7a0f8c1f2827b02d20ae43649456857310ec228844721ed09ee0b4827b05721b241f283e30602104e21684391dfd0fc64da86f3129909ee2de85c508520f941f8842d04f50fce4c589b90cb626f21f8c5bd0b8a10a41f183e51df610e431e8efe86033bec173c4451e0d0ae61f283e328ad09ee222863d1e0d09e62bf868084cb233446885cb0b7a22dc340865b000d09563a3877484130f148b341d387ce0fa42d185a50acd05a60b483e507c6074a0fec4492285074e0e98efb08663bf20e9c43f085a3c120b4c44702d106962bc935f27dd05ce29689ae82d7260c25f89a282d30f941f1844d087643d20aec03b1b2100060c881630001044e2db85c10d090416084810514c903e65ae8a5b020e27ba077c5dd0c6d03a6380938e81bf0e3432e856b0e9d0126969943e806713dc9ae84f8805b00b45d0862f170100b63188635198900162bf940e800700b4001800528d200d40248e27059e39d439b872f0065012639a873d0067) (q (ReplayFast.packedGroup 6 0x157c6f08e36809b408428e402b8ab2157c927947680430084026802a80b71d0c2a887410abe1c1c34585f909ed014634592a309ed01361b880030e860d8c3a082d12542000c1b8836305a215443a0855f09ee1a2a015c021293a00aa022c045009a2ec432d8bb6809b198432e8c40808b310c5dc865f18b500ae022802100b615641b5802b28ba34ac308804d088e390a026c093089a39b2015ce2b0056109c034402b8006379c695802b1c5608643a08e5900a2184404a815300fe1e748e587c30bce3a0c04b8e430bd2013498c409780061d0c1b1874106e217e41688706812b184469580031bce38ac1b1837105a2059c6d5405b811e008402d8e6d0006379c71583630ab20dac2a88371012a0b446d5819d0b520ad42d08c3515220cf40c884271ab63a1c9568e0d06260b846104095804205ea02dc00306c60dc404a82d100b502560018de71c560ad46d5405b86c615442af8dab033a016c72184f709de311202dcdab0006379c1ba8363007e4f6402d8e7d093a356c12f8191047e29c2049c0e701da361c6ad82db0b6e0242010c021009e00841eb809280e30f5c24f405b8aa2157c90d404d83ce13ac0eb4045a0e20082018cc050d2233b2010c0031bf2013473480951d1236dc02d8e530bd210b412d880f24660084710805d24964be428080e51d4d0086022804d1cd2025474480311b6e000c6fc805b1ca617a4216825b101e48cc0388d3f09de157c2a884f705fa025c4388dd1004232ea038c0031bf2083c4008e211afa3a9a02dc011009a39a404a8e89006201142f792c51d4e18346db80031bf21d143a185590abe146c283807100b625e441085d325861864710820f00ba34fc01f808b1ba20ba43fc4071812a3a240268e69087610cc69f82571cf100c604a8e89009a01142ac855f00623a4c93780e4806301342ac855f0a3601347348b7d01de3a9c0188dd11d4e0dac1b8816b00e100c65be80951d120134734804505fa388438c88170f9a1f0c21d80311a7d03be04a8e890a02522c072c7430c2a1c8a04bc5590abe025a02dd24b082e388402d82fd1ba1025e17e8d7d0a4902560af8045000637e404a8211043a38844388d3e812b01347348439008a35f4710948d0b6e025439382dd060603948be4095809a39a40778ea10872000c6fc8603008a15642af85010a3a492c04b8095005634fa077c04d1cd21d0c2ac855f01de38846f0815e81df057c0018df9042210e40b94095800637e43a28741103a208c3e18853108603bc11d869f0d421a0c74b40719c420c6c1748b6a809b0134753855906d60dc42af80951ca6051c6e8851f0a1601c4710831b05d231b422284471d12065469f4147809a3a9c39886531d11025602680950c2e051a0afc7311d4d051e0a38ea6812b01347538095028f1cc474440958e8a1d0c2f7814723dd01362ac836b084e51740268e890c423b743a2874300ca051c69f85ef088e394a026c621009a108c69f404d884e374402280031bf200ac10e804d02be114403f879b0d3235f49278e2105ba50ca022c0451c72025474987351d4d011604a81d103b6074c73486251c72000c6fc80451a7e086401585ed0bde3a9472985e70f8e47ec43641d3802207440ed87450e8607c4744861903a6174a0f8c41103a21d0c2ac836b06e2157c0f88de1062907c60e8830f28e1074616e8e39000637e40228d3f04320dac1b88e2106260c442138e69102e07443e841d39c72000c6fc80451a7e08641b183710bda17bc9108ea528f60adc5ab41d186322c320b5c01103b61d143a18439085a3a2472986190bde174a018c0031bf210cc21c842d1cf23a24729886f27b235a40188e96808b074471080451c7215641b5837102d6017c0308d991ba20c440d8920682d7011471c80031bf20d8c2a8837124da05aa0e8c0451c72000c6fc83630aa20dc4956816b9ad236dc168819f056a064452d4045808a38e40018df906ea158c1b1855106e23a741068db705a2388415a92ad00c607446b484a11d2e097c25a94431ca5011671c816b008905ce30d948c82d700440b98e39000637e43a2874306c615443a083710abe05ac710820d1212074c75386150ba617b491085ef1d4a13d469d41d386d60dc4388831316c505ae95681d102d505ce73c8173087e394a0b9ce7902e600fc219878d1cd105ce2258e8882d73a5c73c80031bf20dd42b183630aa212cc6b4825f090608fc5e4415583c609120a4cfef1d9a055476a41059dde3bcc21a8ef081f3041407c4057801a0522008c057002100a63769154802326740e780108043143475340118022257200fc5510ab216b2008c057133a007c01481bf0f0a05ac2a591811b7e00449178057004236fc00883930b8a16f40f8877505f218fc36a416b802202fc3c28057133a177c32b816b0d2e05ca0b5c0210b9616f43408057133a05ac35d88eb11c223e432d864880330eec00c40b3867e4352055c5911355008614580118022007e45e827b0e19006619f80aa802309ec02b899d00221acc1df8395003e06742a580b28023006413d8011010a00840e993dd07c50f96722820f043a42b21f1c05709b109ee13d869700ae26741f18785039214b446243e3933a05ce299817284f7015c4ce827b0f0a06fc29988ea84f7015c35b899c81931644687408d82ea1482010c5f70d6a) (ReplayFast.packedGroup 6 0x1aac8dc916e865b0ca41968325141516fe2b592d126e1143678f90eb042642ca045c14d011509ee1b291a6801f003c13d4011801e00420e8c00f03a1043e007810e8977003c350416b801e05aa0a0c00f0281057e007815e81df003c07740e5801e0392011c00f00450fa6999875c87cb104c2ae93d08637078c33f41db8a9606b20ecc4d10b5d035e2c092be81ab166c27386c90e110326114926480530834856401da1c24264108905c802f0f94722904f042e4202007c0c9002e0f541e7800f030e46942a8819c802f0354007c4bb0052032400b85d10b7e2444145800f03b20074060862d11f6235444f81c1015a224406b88d90a1a078c3838f4281af035c06440d58052032400b85d10b7e173414485c701aa244414581d9072a076c49088d7037e06e449f8895236e0be41f489330e4a24d40f187191f51076e00b88e3019200a400b85d10b7e173414485c701aa24440678395030e076c0ec8fb11f56366410691a507963ef200bc0c900520a241df8189002e007406c8d6b20de15648d283951332072445c40c9863603244cc4207866e1872064c20701910f9e2c092690d9e1322103c207236e1862103c029097625642ef85810c1a081c2df85d10e0e179c2c0860d0c360f9c2d5461b8b02183436785a907cf0f9c2aa92ba8c1b166419e92be8bcf172c0de88ee8b970d84439915d26e510d68a9936c867b1b3c2d542078b7e174425d87070052077419e82070afa1604a0b85df0c1a22bc4af8955021a02bc79b43e792be179c1c183e683bb15ec0ee43e792be202c4d642078b364d5c30741dd8b364d5c27340d78722172a014c99f0052032625d89a4805312ec06b877701ae186425d80d703ba17342df8187073e02fc34080290232073c08c89550cb63a5c06491a4805316fc2e68681236e00a42c082070cb606f430788de840f16fc2e8870722aa478419e40298b7e17444aa865b005234c431240298b7e17444af87050051077606b84bb03ba081c21a861b124619742df85cd0d0617441f386258c6e250a30dc61b0cba06f426488d48c3716fc2e686830ba206f41f3870722aa0cf4273850c886b081c06b81190637073c4ac420781ae12ec3bb41dd8c32035e06b8393072a0f541e884bb0b9a16fc341800f003a03040ed81d903ba186c85841dd92020c6c32e8f8481af189410391a50ab2077406b801d1ad6235c46986b507ae18fa103c5d10b7e17340ee85c70312035406b8625040e0f5c1f48d96840f062446986b511ad077606b84bb0b9a16fc142868303ba0624103802683bb12ec2df85cd050a1a0c31281db234a077448884350c37197449444358d6e38441068e2e83bb12ec2df85cd050a1a0c1eb863f1d2e197448040d78c3618940d08017003a035c0ed81dd0869186e0d086250b9a171c2df85d101aa24e42e685c70d2a033c0d98649234a061c30d8d8c8c931a446c746258ba2171c1de83bb0c9a0f3c32486248c7f171c2df81db1c421acc108863f1d111ad62e685c703b6076434a86910d6a46947188e13041a37b235ac6b51c66083470a43e787360f9c9dc46f986624d8a374c833265d0c2e2c4872a860b0c2c18283788dcf281c0d646d58ea607ea368d26901ad1aee330880489eb132c928444186861c9a0a6c00d00120532209c58309e90fbe21d841283fb11040fe4323887e0fba16ec3232729077e0ef82dc85d3167417440b3877602ca074c39d01d107a62f481e88d7317b495241d78932075a35bc0031bd51ad60018dee8d67000c6fc42ad87160ab2358d0d116790c7e1d7831e84cf0d4c13346a18c464f8a34ec3651b111a661cb934c8d1341d468e466786de3a12162c00305890b2e00182ca8ccb138427b4657854604a494d464d8b9a171c93546498b9a171c34a85bf03b617440ec87250c7e192438c908b216e08448a74649926a1a448a44625920a241c348872524150326312896b098e0f140644643872e16340ce40c9926e03244b544bba77612ec471862d836622e225dc61903121d0425d46258c4a236c0e788f48c4b06fc0de89688c37229c34888c88c33177c4ac451f82ea147a308c57f24d118362ef89428b970d142e545f787320b422f3c331128d177e0e388b884f3154c13c45d38d3a1b422e5c1df03b20b422e2c4d124d116f68af93ae8a1b1bbc46c44f5899a353a1f1c46109f50cf61f186ef067912ee1df8397234912ce36385ae82e305940b781711d99056e0b2816f02b63b1a123c87b10fe1f843cb824706aa0f22257c3630339127e2be933e8217045c08542078cba23520fac20703e9120e26585ae886b1dac14143e991c6033c49c43e7801e0074060931101890f8e4a586f313650cf637689468637240405688a486331c048b243138e6a1cbc872430f89ae136422f84b48607104c77d40c380260024061411b82360c9438d83b122fd08de1e2906e824708dc09142fd8bda4742174c4e50276147a16ec6150dbe039213dc0830102008a12dc57f235508fe035842084334cf478841f18b32064a0f3c6c90c89075e326809d08f100460088db883a700446b641d180221be20b9c01112a5043e008810e82d700446da416780224f920a0c0110281057e0088666828f004492f40ef80221d8a072c0110ba5008e0088022812f1dd408c4095807e1022049d2ff062a080a03fc7430ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c0e48abd0f860f1c38682890df11c5637786ed18991be635487c3078e1c344f38395077a0a1426b8e6f0e2a337c37c80768f8733ac0e78c9c8f6b0e7c83947ad872a289a386cc9d19d6072455e81bf0f0a1c343d68afb15de2ccc1c6822924861dec43d91a9262e1f840538b0504821ebe0f18ae08f5b1c3435489e7072a1e1451387ad071a1ebc3308867181a27c45fb47af99a615ac63947ad8a662f7a3d0c0bd23511c3605f828b0e1a135c3ba80dd006244e23cec71917791d3e3a78b2a84a3092c12883788f371c64a3e478d8e3231ca3c1c6f5260d1e063c080b1015e29e23c0cbd3015a2aca3bdcafb1642219c577476b8cb619745e947638176517a354c6a914551d6e2688708854b1d0c1524733837a2caa375c4c519651aa60e583508123024437541038122040a2dac0910b690d46515873306a1123632d848c86a3070455e434f8d22196c26191630d520d441a791688e9f033c60247398f46419a399c73322663272399cceb039a28aa38ec16b0e951c6e14c8df48e2b1304665470d898e130466e46f997b22e440f18c468d930a749f846b78dde1be2341c29d1d3101b69ce820300da47a2326c59b0c4918661e28237035a049c0b5456ba4860dee8d8937086e715f4267837286d33e746e241db8bf2101a048c0910392076a19ec7192365024e1df8343278e04bc17c817706ba0a2402f809306d10246048833d133506c62ce814103610cf645d837b067902f605b80bd004515268f0835b2785137e2c3861902810f86021927486f70dec296899687bf133426f437b8c9a16442b583e107be1a0c8f082ed06b60dec37293c30e9a21cc2a4818511c91a0e29986828d6b02640bc81150076008a341c64d039e258434b81bf11d1193629d889884d309a4247464989ca04ec95a45ad878a05ac0d443dd8ef604620edc091133506961df81db2359024604886830c910246048895b07ba16b40d2852f22f10f762d6818328b2045c1ee85790b3619321eec3e107be164c41883dc8b5b16b44cb46638afa133c2d4464d8c5a269a324c09112b518b62bf87710b5516b62d6862d0122256c47286971176070444c45ad812244cc4ad40918122071c45d40918c9a14d4048433da776269a048c9950122193434f83c726ea1ddc9c186b4812319342d685350e8e0cf40d2852f0cc61924267898713120bb45fc8ddf0bf20242324c3c70eee19244d846638b024afc4cb4649a70626da2d6c6490b5a4eec4df45ad8b5a1db42c084cf0c9a14bc95f89ba8b5b133c2c0864d0b5a1664331852f13751926326833d131a264429789890b321892054c57d015216a231bc59925b51846011840309ed107e010856687b7107c21085b70012102a19ec64907b60694308833d12f614bc96089b6867b184431b833c8c230cf4308859b0c4a1ada308c61107b623dc36481b511951b2619e93750c911ade1ed833d0c92071c9ba88ca8c230cf43b681bd038e22843639376867b0cf4324861123ca269c472857507c20f7c0c285970ffe21f4247892a8c23071c30888a08d6b14bc4cb46b38a3a1a5631082da867b0f6c4d0859b0c9215ec19e87088c4b15fc31246498c922652326c1a512e519260d2853512e518963b685aa8c2306d445d43a9a57e4a7c2d741a5875213444d083a9099606944c083db838e0f6c45d825b134d121e1cf819c87b70e0c2ba83da8753121c47284870752189430888fd107a233a30cc3ff0dfd0f6e1ed83df0986196c9af8d2487530ea42bd92690d290ea630c81a50706121c31286490c9a20f445f888f06c24f0c969887f078a22ac3cb88a906520ea2326c0d7114119262438649107a23c429488e88c93230c29488be8c4b071c0d2461983960696326862512b618640d2848711fa166c31f41a58c4a19344ad86190d4226444df84c3034918663418183071e1a542cd86b30b5e18fc3b986490b261ad430c89808d6b26dc34b853711391ace34a859b0e1218fc4c3861913621a863b985ae8d2b121c4724683a26622ea30cc3db07be130c30c46818b3616042d6462592b6121c312464d890e12e426584d1034a256c312c8e50a1f1dc42bf860e834b256c1ed83df134e26044d0865b2266069445d43dd87c20f7438b850e890f121c31284d10c6f1db42d746258c6e121c4d0862503722262312c5970afe06f44ad93a70ee218944a785ab1276166434887bf132d18de2cb8487019e268449d81b9113218940de895a8c4b0e5c9d38771000a0ef41ec894f0dca0c74a0089128b9b134495f4489816e02f40328022890f269c0c281bd090e13442d787730b2e173424489608b9b0f841ef85710a5215244b28873257e49042c088b08913165c0c287090c4a15549b693d1110a255c2ba85cc890f269c0de84870c7e163c31b9133030a0f841ef84888c6f269c0de848709964aba244c8bb0af215243fe8873110a18dc28244878b2e121c4c084c31341121e4c0818507b60f841ef85750a92209c24384890cb6029c4b687a10c5919261f083df0ae21524993463f8afa479a31bc72f094918b60d988ba8c4b4b044cb461b8cb64fba30cc65b0349179e1c892488bbf30240678b2e887b05ac0d84431887a44342189124887b112421e90fe8ba30ebc9c345cd87be0f843fe44df87f2160c9bc83e524aa138426f815f016e003c31c84708b8f) (ReplayFast.packedGroup 6 0x1962334c03f081d14963348016810b1fe43ff80848287050c8e2880e89ef15dc29244018b06100427b482787fa11aa402c8050a41208e9b88a14854b0eec152482182ea011c2c642b7856e400240ec6f3167117fe26e85fe902f152c97548138a9a152c28e46478b76191a407c1431c9606c2402c4e30e49021e26e87ff0ff2021a400c23101491ffe01f84f68ff3018403293448fef4b7481083168fdf014427c47d1819e302a014c03f2681007600e8029042a086c82747cf80ee1f3c10d820d21411f3e8668211211900a601490808f9b152c2ab84b48f8f16dc83047b58ac21ed23e1c0cf13c51ed62af930506f1092e00183930496439a3a8d3850ea11e9e22884451df90c662c283188f1f1e3c58a4689880e17e4344479d89ba146c03792da83a316240e8479b89822aba3c7c0cf17f51ace098859d0d664af23c6c03f20ed1df601f81788ef7033c601432d814211e20a2c145065a1dea0a2c32d0ef904f60a2813d00451df619c833114111dee509833518311dae6548c2f0dda30a238ac71517f11cce2a68fa48e531bfc95182ec8e2b4d741764669806a11b221ed3c103fa19a487a4431878a10f21f8c43107e1163609a858c8d5302d435446d9826a147403281788d6b14ec2998a288d570d9c8688146827716741e29167035a04ec0b5431f8e320c7a16cc32b1be9075e2cf81d705b20cbc14282d903ae167c19781c9037e29141458a57098e02ac34888890f261aac3188a4084ab167c12a467d8a662c5a2c6c12b004515ce095817a8a4b051c1bc42d983ae06fc16c87850a662ca21b2c023001e4ed216cc1d7053f06fc0e78b1483af167414f839f03ae0f148b381ad01a241cc0a041d7853e075c2ce83bf1bb2517a0ebc1cf252a4f14098829f039e163416c93c5279a4e7406685490b3a167c29281d70ef232dc3658253250a017c76b8b7483af075c2b942d9a7860d943da93c5026215241cf93cd0b3a0b622b9c68b0ae614cc63045738ae614cc6144525817e1df40eb868b0a4a19f42b9cca90ae519f65f98c6718ba0d3c6344525984a30b4617834f17d10b661a38649277646049dc854d016a008c03585252676094c16c458d8c921ad49dc41d78312163465b93770ed2075c33e86d8853f0a7c1e293c30b3e0a1490f46f98392073c552429f853e27349e280cd21da4f340e781c9152e29fc38c93710656221c44487f30fd237d41ab85d0853f4f342ce8697077e06b408b81c9039a48144e489cb0e320a7c9b846eb8dba00943b88ceb0da2072455e46e79a8e33aa36fca9f1f191b763688c9d038e2af2368d3bb00491aa605d80228d1f1b7407e84e88cdb19f433680e48cff1c6463146678e323222282c1bf0392294a245c71916d50c3618686df0e51100e1e2822f073e1ed419e85ad02d6043c8c49166867b049c373429f83f20cac7328886804b33bc33f833d0512009433f87a70ef60a7c3e381b315de2b844798b04853f1aa41c88345053d0dce2be85a30996107a14fc17f27da0a7414f817b02fe063e0308150804b19fc37c802506e61f32012cced0d521be433f87a7067a00942be94590b3618fc3d880d1021e049c3c786eb031e139c30884030e6602a4372850510f61e4c1eb8b9102fe18cc01d86ad0caa381a0c7c6f9067a19fc354859b004a18fc37587a728b20bec14283bd00921ec4068878f04e619142cd863f004215f4a2c810f024e1ec406692d30312183c05486d107aa0f5c1bc818f0e2a0aa428286e110f6159c3d28491057203d4056853517bd063e0668667092205fc15c803d05ae1b94282887b0f4a03d405681910f3a18bc80f40258d521be433f87a7067a51643d880d1021e009496983bd031e054c024877b018e1a1c676818f0f020334130838f0ed64fbc7c2800710f60f5c13e82770f1a1e947ae8f7f1e9a34b4261848b01ea1a3c22488768ef719fc142833d8f4e1be433f877b067a0dcc3c5433d8f4e0cf43c5c1b316550cf637c877b0f4e166c19e8ced0c7e00c4375886317b10cf635486f90cfe1dec2cd863f0042516408b92d30f620efc3d383930f9e1e2c38a850510e61fbc3cd8c15191231541db833c8f174b4c2cd81890afa35ac050809f0f16159a3cdc7150a0a21cc43d915d0fde1e4c3e18bf717de1e6c8da47c38d221f0c422919d098a31b23e7c59b0c7e1ec41df834502fe4da46ff47c3972e2dac92091b110891dee3d3867f0f861f3414581b30ef51f3637c867f0ee61e9c0c786a9077e0a2c273939f018e1e0438a868b1f151f0e3d387cd0f8e1f0c26181b316411f3633f86f90d520efc3d892d300921f3460a8c890e324e745cf832b03f242dc1eb90968f9b1e9c1c7803113d2332a3e3c1b316751f0e1c781b315f649ec59047af8d22171a3d3c6f90cfe44cc55e467f993a071c33f4733880613ea33fcc9d0d521be43e187330f4e2af41d691b7017e06f41c18b0515de0cc4377860507922ccc4048ddf0fba1fac05387af0cfd1e9e2cd83c522ce06b4068810f03362af2399c7330f4e0f9c55e47a7a5a61f1c66e8ab318e646dc1fb83a7187a1dac3d347c7a5a633b455e8c790cb646dc1d387a7188d1f0e64e81c7193a1be43548abd0e6646dc1d6859b25a61f0c3e3857119c51f1e38a93630d6e0ca460f47c3a3c2377c386c35b1bb10c6e199831a8df31f0c1e3870d0512)) (q (ReplayFast.packedGroup 6 0x279c449472d802e1b343964895815e02b45d8489390b6073c61348918dda2a32447c1c91515222e42d81cd141d220e476945090ff3a3c8f448718cc2323a33fc7170cfd216e42d81cf039221c41df939f0d2e21f629686ea90ef0efc8c0854b1bc921c6552839b23c221740eb8ca490bb4c5c1cd91e110ba4ee2437c0f301d63c8c9678fec90bb1f0c9e28ca490b707240e79295039a216c06489e713a1216e4e888579a62351a429c9e70191211605f828e8a7714ec29689d286730f1c19c88528a8b0f0c2a246678e2e199a415cabd0a4e2aea403c23123f9200e01d92a68f8723b494047a78ef2502a05dd3b9230202ec05a854b021e06aca0d8176847b0a641c28809047a1fac37146118b06184211ec807101213fc8af823c84874c7412142c3a6261bd408682c28f2f0ccc7cd4749825250d2107c20f1dc241f410b904c8e470d74966410186ba0402373c00d00120542369cef502c24012107c20f04220874775420fa152083c78b46b78d6e1b4c10d820d21491b4e83c821520951ade86c905704224242109c6b70426085410f8ee8842742941098f148d7f1afc3d388568d7f10fc225844d1dfd1ade86c8ef5042e4242342cf0f08723c122dacaf10b6a2c1a341cc1321e119360a9864c85b30a6416c46778306200a151c2a326a50b663c387f105b119ce29a8c928227044c98f466f8d22301a326c5310dcd16d60f18ae28a8b0d0434141d18cf6074225bc6b3278912360f18b6c87db0f0c74c429b8cde1c2a081c3410289024608185b501220a6c15f431f8d220c7c42243e1875a19ca152d3cb2411051614e93e880a728b40a28a25054a0a2c029835114620a24502886713f50a965128053054a0d4489993cd146228bc32d89d127de02bc439887b142a0ecc38c915d10561d9c2a2848c854b28941f88053054a1dcc9c185810512173406d91790e7219347e283ed14510d86363877e854b0a941f843518b3218b2152ca2500a60d449c192c11a621dc425c8a31145e196c50782a528750486192812086a3014c1a88771256228bc5148a310ade1bb432d8749054b21ec3c982a486a3166425b4053944a014c1e3836106a20a2c1448a0507c227ea326c7c31409121e89983f086c30d84518850f07e327440d989e286c34eec5184053944a28bc02991331462196c4e8861b10f61e4c26182a5a69227ca02cc6ef071210d2029ca250a1e1dc43bf8053090e488c02c828502aa036c06e8feb01c609647c44059890e001437b877f0ee2044c06386bb0e464bf47c640538a1e121c9118771000a1dfc1cb874106c20a1406e83f1077617cc32a824f0c9a014c15280588c9b27140d989da86c300143bf85f30ee20e5c08986850d3217243918361077a0f64163930b1a7227ca243c57f27450fc6393815510b645621f0c3b704b50d8606e8a2f02aa4bf48ac4145828a286212dc6d3269d051612d8a2d144a05141f8836107c21b7496086cf27050f861c181c7056227120a2c3f106c20f846988383075a121c439887f22ba1e5c9a786dd279a05141e444878aea4704507436190d60fc41f083ad0b020d8436e93cd090e16041c19181028a465c438436187ee0d821f8ca310c9a0f864e1886f1a620eb41f0885d0aea1adc43b43e18eda19dc1d18cb726ee1da49c1940d07c216bc2688f3f0d7e45e421083f090e315d424791c113ed21be4e1886f2776217443884d10a6a45e243bc1bd13bd21c64e185810b964afc36e486f837a27921b0c3ad269e22148af8361091e27f2436c33707911ab6829848e84b72864516825b07ee21aa12dca2d145e2864512825b13f60e0c692887b0f261f8432d84c30d5a02c49878247043627ca12dca311432096c435c1c713a1218e50c81bd13c5217650f81bd13d90c7e44487e9110e1fcc18f485b942a1c7c51544b389664dda42cc57b09f10d7e1af819c90070e1c4014857a202111c787430385720c0a429ca150652286235dc0b1015e271a0aac6911409037e053865d01be4acc0aa456b815a2eea0a1c33f26010326064814286f70e342b540c989820734064837b0b3e135c0eb8a2f039e02c40e4865f143227443c293bb14521a1c51886bb09de40521bdc1d713f5032694980c9279a075c0e6885327760dea429c59f0512487a41dcaf30cc22d022e7c0b114e512fe1c1838114b103260648143839a2892064c83b02864a5c2e781cd097e13cc06693bb03ae214c05588890fd203241a78a0290a728fc4338a00897f16440e6814303ae06ec25f884f8b3e27aa2e7c1430a7616440eb81c5097e07244eb44bf897e173a0a1c1431077073450241bb837e27720a1d29703761dbc94983bf27764f3414580c7028607340e281c9240a02c441d89ca838b07244e341bb83ae4a5c0dd81cd0f0a07142998a36838b219c42741bb83ae06ec0e2837a904707244ec437b93f628c43698822838b167c9e685b0837707140dd8ac314ee0dec54d41bb837607149e68a4e90a3197c8ab484f8a7614cc4fe48438162290a328c65108f120fe32d865f15e920ee0fc8f52907302bc0588a6e906302bc0588a768ca319441bc448d8aea1232045c1750115179e1dd85e689eb0fe427a482f80be212a123c37f048d03e60a980f886f70dec24742698b22123c13488730e6a5042134c38304d1203e3488ca082874e740a146598776) (ReplayFast.packedGroup 6 0x516142814481931d1c06441bf80b602ac0e281cd140a06fc94887470eba0cf401241bf837e13020e2d29500b702ac02d874703ae216a0b3c29d07260be41a1930102f605fc125813302cd02ae0e680ab098e0714411871b1555071605584c7037e07342cf852d243e387c14483970ede273c18684c10516031c0e286bb240a151c134452d8156016c14580ab154a131e9dd88052776016c1458ca281570734296879b10462aac02d828514da131c56a8a8701561a443cc479b839a1e6c5184805839a28c23cdc05b23ca075c368852719d114b60e693bb13a2016c0eb852d15791e061428bb289bf167426f92da8e9703443a5475d8d2e214a0a2c05b028a06fc4ef41bb80b606ea064c0c910b51cb66058729819e2cc238dc28b00b51be60db827a8d671c5c54f419f8e1e067a357cd131092374a2e7cfd50a0e3f1a1f7c3ef0b9d184658883df162d17fe190871a86b30a6411481e306420d62151c385054501ae21082fb00d606a22dfc10f0355130618684c113bd16864078bfa8a7304c40bc448b8e2e122a092c2990249032e065861085870e1c16144b38eda12ca0dbd2fb036d14ce35792368a0b0ebc44543e990ee2fc2186c2ab113103fe07f872c817302e4403429f8b0e1ca20dbc36d061903be3a183e880b703bc02d829f036e2bb214fc0ef053e14cc3c28a7681df06fc077426983c63d1a077c1c9028a14cc29c83690a0a03bc134829f0f0a016c52c85bf1482292419981e30686417436286cf07ca1e6c03b40ef853e14cc3c2805b0a0a387c76f80c70ede03bc2c28397028a4df42d0453980b614e458e45a19e8e078c0e48a408a0b016c14f85330f0a1abc1348145235e23cc35983970b0a4df437c86450b0a4df48d781e30b4214b403b850508be17fa38ec00f22ea008a189c313000d1be631881e327564202299c53300b606fc59446df911e2be22e7c5cf15311ace0df88968d5f06fca20456b909205fa1fcc38d091e490c61d437f8666078c31890590f8243721a9c3250bb90a7e02d829e85e7444c3579088854708a415142bf8652308a154c2bf06a60dfa151c29906424d2a094c129054509a602d80ee8197063406540ef828a2c02065c5830ace11d4308405b84d214b402d80cb0f0a1a5c06380250dd61e041cb82f90e4e072436f40cb84d214b436e85490df1016e2968269028a032c1df8697004a1bac70f828f00b647a40d680d301a2155430893d102f200346ff405b8b060e5c3ae86f705f20efc0c481270ad60aa4005805b0e3a459a065c2690a5a05142cf86dd278a032c07784dd0b3a04c428e86b300d60364179939308ea02648f1944685e7032c26e859d026214742c186b300d603641fc84cd1b39032e26e83c501964f4435940ef89ba1674098851d25b618840c48741240611cc0779393285a1acc179928306b60c2a02dc27300b60de238ec127025a155430845bda076142488e4591a346459a2b5c3c50312049c087816b1e4a15aa19ec5bd1d010496190812484d3201413486970e3909a62998591067a20ac5eb8cc919d209a464d482b8a6620ac60145919056130429988050b22300c67483b70b7e4ebc63b8873279a45749a786d08b7b16f44424591900a066c4158533196e02dc0878591039e2f5c64d8c030452387c8f48ce7019a45ca415c80506021c7629686d0867b4eec402410183360404093871d021d04061e285ad035a0cf42aa8100900b07240e788051549131e2638ad4900b1a5c41546c9868604bc0bd437b839a27420a2c14506f64a5a324c08302fd0dee32493bb05560dec26083c52786216a1bdc1450c9234c40df837a8cfb00ec76b4649828a0aac52584c1078a4f0c42e453b835a201444d437f86fe21b21bdc1cf0cf909561a086c8828b09540a2885310ad09560a28255039214ea12ac2ab028a226412a813b0c92032212ad293028b0e44155834510fa051426091eb051209520a2c8931a6221f40df814506f5224e0df889290fb0d14155859f10fa4eec45084c127ce4d6a450c87d1a6206fc9dd8e1a90fb0d141c888a1077e4f0c43e91ea914306fc44b81bf0a6614b42828319039229420a2c3450289210e4218edf15d5227e021935c85cf20cc173932c8c474ee498b9321281a05422b5d167046a464a1f7c0af0ad50c0e4198e5f05cf188c29041d18b6e16e40e842b986060ae41f782e6913b471c256489b835206b49538e02900b380c021881686730ce45ba46b5900a1472324c6b5049313749fe41b1878a1924124816b0e9606c244cc4c1252519661c8865886f72bb4585837b1651225e0e48a5891270724527488f8d222cba445c229270d21de26081bf15f109468c08551030e0d141c883bb053a0944980485b8a5a0092260c1cf0982222c5f5885b039221dc541485b90b6075c42ec52d0db9216e0e4885d14fd1eb62e194228983216c26087ad1126223c1db85910e2e1d9c44481c90f262a4c52d84c72735224e0eb81c9151d1eb6260885b0f59223e260885b039e0a2c61347ada3ca14cc62244c189820a3a396c6e105511306260885b111d13069dd889311161e1442d88970f5a1cb42608c431762306c1bd8c3a8e5b1eb41ca889b19be2264036889d07ae1cb244ec17503491cb600b872d0d9a01da44dc39526b61b3c3658cdf113201b43e7489996862d844338b58912f))) (q (q (ReplayFast.packedGroup 6 0x9a6134908885d70d1c0ddc13702f103be02086d102fe03bc0dd81358b0e13746ef87ff0e2a15cc0bd8135017906ee18d93bb06a503be18d93bb00821b440dd80ef0a9209ba077c0410da203542b581bb06364eec14a830d07be190482e82eb01dd0d4e0dd826e86374eec3bc430d80b606ec3458c1320b209a612d81bd04d1046602d811885d706f412d42bf80b619cc65342a9893a1e8a14dc05b179a30d4663823d18dd09be02d868b0d0509a602d8bc704de30aa12dc05b0b69073e02d8b928377016c1758c2b06662dda0a7c05b196903561fb80d48237046c5ce86ef16b9046e37686f316c1035606a93bb0516025e02d8096820716ac2e6877681ab0fdc06a40ef80b630ac6558c99163231942ba942081ab016c1cf91e100d74eec3458c1300821b440558779037a01649e69279068e43c202cc05b1659010602c80bb00820a241de939f277646dc3ba404180b246dc05d82610a024eec03580d5262e4ee41e291810206152c8b39281259e45c402081c50d3e06fc393877910de44fc88a8f232116134c2f484290d9a09dc8a78181216d035602c91b71a6203540de85290619035602d8529166901ae9dd8059236e02ec143805b07b901660dd913300d6046c02c80bb020209a2035c0590376160405d8501055203bc08d93bb029e06f42c983ad039e096c1e2823701be1c5c4309067110a4b3c021915f24861714035829b01aa13ec15c86e5175e2064618429b87f22eca12dcae904b62bfa0e7cb0925a60afc405411b80b2309a077c0bb050e0aa206fc59b0c31016602c91330375016633580bb03760aa402c87170a021c9c077811b0a52037c0e781010a5e18420e7d1e106b6377c8f280bb0a024c8458a859b046e06b427380d5107a05ac3ad92cf05f61b0c02182b9000e21c45e040df962e318420181010766037a08dd36d110e1fcc08d8c5e81df02ec0dd82a900b203bc9dd8c6916360a64192859b078a042c0d640ef89660d4c63440598cd606ec9698b1505361bbc05d81bb05520f04077858126da016444285750fba1fac1ab91e51bbe029c0e78bc306362dca1abc0590ae2326a0e7c663039e15548ef429b817606ec15483c1194603be2c0818707464dd43b6835f01de1da414d937685530a541fb81bb867a0aa405d828903750cc602d8b6d0d5a2e2a11ec38907924d8c2a1823c855319ac05542478cc202c4123848e84a30cc40f182a8842f3b6c6ff8f9e81930e242ba86611a2a0d5c3a840bb817644cc05d82170176032412880bb236e0324134c1bd160109468db8c268497414c3a6421980b62cfc0de824a8177016c06480bb07d234c42948c0e8177016c064821904a209a43a383b706f60efc1cd9317277246049cf83450a961dd405d92570d964e7496794851dae2e2c12d8b4a8737016c246437b81920864128826906f602ac1c1828d0176075c18e83e086f7016c610927918560e0c1f0433d80b63122134d3bb0399094602d917b0a964604624421980b6032410c82690f0a0cf49dc8345262e09443a385010e4e06fc04b828b0c4637740a282ff1dda182c571433d80b611f2134c52906f5094629484008433016c06482510e8e08641ca878505f21dd41458103160e313c6098bb50ae20e3421a421980b60324128821907360d049c79301067a1b940648219076e15c413494271c7509a606492df04d109461dc84c104a2040a260c05b077212363c2847d8a52313a1bdc05b06f5100602d83b90f0a4eec67c43b98496016c0de93bb167d0dee10c839b067b0c340de91e116690c3602d8da88433016c10c8c2a84d3016c5e38c2b04521bb46f9424b80b64eec655421980b633fa06fcbc504b6325a064c0df0192085e2c0859b20ce1c340ce41d780b631ea0a2c05b18ea219c5df40c98cd6016c06481bb0e8e037c155850101560e543c2868b1826051439381bf22b60a2c1eb806d19be43bc85a9087041a14a45cc4145825e0d0c8bd854b22ee21fc0be40c98cd6051489980c8839b016c67941458cd605120e2c05b0c25051602d93bb028a32aa0ddc05b2776025a0c2c86715d9037e33580df226606ea06fcb150376061406f87470556071406d878f03ae1bbc0e641d78b02133c1ef86630aaa100495d80510e0e1c5c2e18fd50432108c8bc84331f9d073e6ef91e1025202f4099817900c61c8a0e6c389086a15d464a41c59936037c2b88058837706140dd805b0556037c14587850e8e304c0e28afd15e208a468a89e7164507163c280df05160714294805b181e4ec464140f580b603d20e4c05b019e301a0e2c05b0f0a0aac3a3868b18260e541a18cdf26de21cc9898be10c0e2e620dfc05b22c106ee02d8b19030a037c1c486ef086a15c42ba8ca719320f7c2978c92830b0614899818507ee0a420c2c05b01be1d1c04b40df8cd603243c293bb01be14a460840df8192037c9dd81bb16620e543b982f9076e06143e8828b18fe0a646f487bb17b906ee02d81458f0a14a467c40f5891a2efa06fc845019244cc02d80c90f0a164c9dd8ce11a022cfc60b8cf90ade1a4426181850772033c26d916f0f5e46fc44288890ffa1e943f4847d01ea09ac10b8ba281934eec65140ab993e016e0e781c900b60dec02d80ab037e071414481cd01921d1c3ae80250a4e1e1451440c9839a460c4278145019202fc8d480df0375) (ReplayFast.packedGroup 6 0x1c9c0df90df1436416c318858707d2075c13181e3015a0ecc24a8d0b067a3d8c44386e50fe60b4c9bf81d10d39102e24481b30d75100e2cf81b309650dfe12d81b30966078c24442c389b24332122c32b03ad08ce0e08213043f00441f44213837201620f7c4350022134a0ccc0ff06f104fe14481a4804f0a240d28289050a06649c4870f0f8221247ce811907aa337c013813f03de15bc1e08c4b015a084c08683b927ea500c40241efa7123e7409f88490f8207840f7865d100e12cc34193f50ad60b0c37a8919021a087c80e41efa7123e7409f87c103de16d4341872b0b0a4cd42b541efa7123e7409f88490f821c3c32f81ef0c2220143cd93f5015a1c7c08682139e663cc410f8ea883df0c2c39586730b0a1d6c379837e827f100c26d865f0cba102c18584c0804f0a24142819910921f04387938903de100c1448119050a0664387938907aa212409f80270f8207bc7ce824509820c2c119840a83df12d41094027a712009c42487c10006136c3dd821302ee07bc1388304848b1d1c66f88490f824e240f085570426091421a4557a712212438784b584ee07d212ac4350366134a0ccc2890332025a0e8c18904e639ac0b5419983320e4414291c705120ef49dd84b5080615bc1e08533038202b40e8860709ae031c3e882551eb20cac1d144b5a77612d423d80c70b0e08ce261847b0cbe02c411944b5a38e216c3cc81d18312000c0e885890616207c25a82c90aae164242dd3bb10a1215e38681b3091921461f481b300b1066602a82851f220662122c0ad048a1f8443d918b039906661c8819907d207040bf839e907f0be41a1835d07d90c4e3438312907320e40568a80907713d42ab8bac8f5f2bdc0d98a808f4b06e402947a18536159a391c5b727191b4e53a865d1571193641f8aeb0cba2c9a295c83b1649149e53e8851156d13ce1b8800305a10f7e1e58378869f0a2c08c413f87ae1b4a008c13f09e644cc1a783df07c2149c00843df869e04fc34b89e700a61e141df93bb279a44cc1ca852b0c9a0f641ef88050d0e1b4a293c0d107910f7e14486cb0d8a0f7c3d287af00da149c33082128c9b0f5c08c82890a6e1c8a295c34f22660a141e443e18076517a1a7c13f09e603349dd89e722661e640e6834f07f20a2c16ec8670b0d04fe89986d100820e7c09f81d70da244cc16e852b07c234c419e41a587ae046209fc1a50da2010409c813f0f42014c89987850c991b4e369816d02c63b423e8d28f07f10c9e05583270fa202ac18e81c707d2214e02086410da1213e14e825507d9211623291f4905b118c01f840c905711144168cb90a7d016e02d943c9047016ca1c466f80b619ba029c05b00a500b602d802c903b016c62b481980b6304a407c05b10bd201e02d8dac900b016c9eb47fd80b647623e8c05b14390eae02d83aa864f016c19347bb80b627fa3d7c05b17551e9602d8c168f37016c569479980b6333229fc05b0a7d1e3e02d8aa08eeb016c610476b80b631d23b4c05b18c91d7e02d8c8c8ebb016c65e475b80b633523a8c05b14691d1602d8c828e47016c607471f80b633e238dc05b19851c5602d8a548e1b016c591470780b62c3a35dc05b160d1ae602d8c988d07016c5da467380b630fa311c05b1421186602d8c4e8c27016c615461180b63162306c05b142d181e02d8a3a8c0b016c4ea45f980b628f22e6c05b177d16d602d8be68b3f016c578458780b62f6a2bac05b17a915ce02d8bc68adf016c5f2456b80b62f822a4c05b13e914b602d8b5e8a4f016c5a944db80b62d2a269c05b15c5131e02d8b6c8983016c5d144b380b629ea247c05b1551123602d8ab48913016c548447d80b62b1a224c05b173110d602d8a688817016c5c5440380b62e82200c05b17010fe602d8cf087d3016c55f43e180b633921efc05b18010f7602d8a848793016c60343c180b62b421dcc05b19ed0e8e02d8c8a873f016c516439b80b62cfa1bdc05b198d0d7e02d8cae86af016c61a435380b62f3218dc70109f10c3610d821520990bce854907d041a4372176c1651b550bae04c891a857f16048c0806a853f166431f429b8e861d14072426980b61d7a12ec05b27e5087602d94068337016c5df871f17c5040e3b581bd016f02dc58186ed161102de377881c80d70104368806b020602dc2cc85810b56198c3bb410380d6010436885810c1a01ac08180410da216049aa4103816e01ac02086d10b321604081413581de1e7c86e8735229503be372872f0f3e1cec86f40b780d60104368859901aa189414a406b81aa0104368806b01de4eec05b813500b6066c9e69279068e09ba09ac2ed17f21ae4231825d011a04d20cdc05b05021a2c609826881df010436882eb02fd02dea0a806b80821b449dd80ef00d602dc0ba819b0b0e0bb426e91e11bbe2fe43ff835d0bf24a8c20593a9091214820cdc05b01de02dc035831d27761a2c609831b229a0afc0cd8c35198e32f41d686048337112c222913d22260aa401f9226816f01ac02086d103360bb46ef8bf9016e227a0cdc05b063601ac077831d2776035402086d10d16304c790914d03364f349e183a501da03cc7c5913d0552444c224829b1925066e8a68f2122f2112467e821d05e502de0cd817924c602dc2c6406b81de4eec02086d100d62fe414f82eb08ae0232035c05b00d5)) (q (ReplayFast.packedGroup 6 0x519c38d4329805a0d4a135c14f043b4b4c8bc4203815245e40088c908153053c8bc859b043a4b4c63582030afe09ac05492be84d7053c8bc821d25a631ac1358aad06520e041e385b4815302a431284d484d70f1c0a782bf043b072c5104203875a0ca410e837b038e2ab41018d312302187c3ae421d843a472211ed4810e1108768db8203878e01ac10181cb1419080e1d383290396014c51180bf0dde08f44fc41f789fa1cdc397914e83af20c4544417790622ac40568bd0821b056c029405b80b61814311810d0ea1016e02d8443091104ce0e882731a6a053205ac4c106661842016c1cf005a1b2414281d7005a01b405a8321004e0d3c0fc83d70516208c24740b580320cf2016c02d10a100660e78177005a0d1414280b500321a7c33780dd10a21a5c036812d0e4e06fc8f4805f0a19006605a802d050a1514099802705160954242801907f207dc38883b70d221d9444487e90f2609ac075919c816b00b414280b50a8a214205ac02d050a02d434b8255043a048c18f817785160fe205ac727037e009c1428203068a075c30581ce805b1d8c00880bf069e035402093b9068a0a1436880b50df616341b2802302ee017c145907109ae00b43e881c91fa1134e1cb927282870e440a1448f81ba424a1eec3c5035a16b42aa92b4870f078c2c3437d8ee6076219ac33518950af63c781f907b9087e2ba8052840b087c1cf81cd07f21834058828b04090a8e151861307021222151c37d070e123a102c3f9039a1834058820501aa16ea058c1cf2776081406384d305460af405885ed0ae50a8e3b783970512009c2a382a323d61a5c0368441037e3d447a281f90c3303d43ba42a38806203c1bf86190e2a1e3c15184888c3308a40d9838b0e0e1aec111c241215e1f6a102d3bb04461dbc1458289273e0d1406384d3077e009c12a861903661c1c0fc832b1e9208149c046198e2a1e3c06781f906563ca49ce8f488c1b0fe40e686079c3e088a2f6c1c714ed16ee055848d838e0fa20e4c1c900b10af635c81c70919088e05581c727760fa2048c79b03660e6a03ac38705320cac37182bd04460884378862b00ea02422dac80b0db9087e10f85748147028c1bc4575839602aa269c83109a615d2104c59d0411087e0e681b9043d16462cf801114ed162635d80110911087e0e0821f27761c522b8c6d90d5109fe1b6827e82730f0c69a81ad02721aaa2b7c8ed1bfd15ae1a088528aaf2b5c0868a408a9f295c56787bd18f915263798aca88fb16eca35447b8f5a4c0a19ac6ef0de633ea134c269066a0ccc2a442698a5a0cec311425184a209a45a78b8e84d3197432d8b4684a3333c5a68661174902c6035826904a201ac19380ab038e11ec11d80c701621bcc2a7847c84a301ac05581c7086a0e142ab87df0fba1fb440482508aaf01ac05581c7086a078c1c280b125ce155c1ee454f80d610d40f1823b0dde1e6c2c283691e760a542a78d5d1e8d155e03580ab065e0c0433586dc8a9f1b9439b87590d963d02299c6b9037a1c32288d3b900d5134e05880ad091912d638c8a9c8967206c2d5407b80fa01ea24ac3570dde0dea03dc07b0a91110e0838618887b1e6c0e085f888571e3c0e0860c883307bc0e08548879313bc415426f8ef209ba1e0c69f03890ee686783b921c61a9c86d43b9a19e0ee435290d887731a8c86743a38d222d420aac155145d0c5e18b844d089610cc7834383a1ae43842278ef8862f1a14228843b222d0bbe1778cce861f153420c430b886e37ea169c5070a1240fa166c2cd0eed052684a821105e5015e02b814883fb0b4c21e81fd0e250c1e0b2816f1d963b3c1088ec8840f15c410342ef8d222ffa169c43d05a6110c2158f0685a73bfc21b90f685630e0c15842c386824cda157d36508121f2c185427b8a9e491213ac733257d09c62db925c84c7116c211425d837e43ca122c5af253e16a2119c62f2385080621b844321964cac86141df9cbe0bbc99641238e0e06cc3c740278792009c1448096804f0f2411981cf048a048c1448027027e04641ea833326020cf2091c245051204641ea813f004e0a14131839f051204643a083d5027e009c14283bd26024eec15782f1024609d49e3827702d63b5c041802d04ba0b0a091c027027e0a2408c83d526020a143228123010605f4097837f1db203b479d41238512046432283bd027e0f543a082f1004e0a14100871d046a04643a09301077a06341bc8a1b04f605ac05082710b120c1c091867b03be0c5c09b82d2860f0c3c40842718fa2135c1bf8076840309dc08e93e104e208042f691f900450bc60c58657060e1d22157c2890232009c09f83d526024eec14282af0a220a2408c8645050a031c2c4874107aa04fc1de82f1074603040c6823508ea0ee412b8463095a047446343b982fa0c1450d8282874700ec0bf42f1827e0264007817e85a71bac1bf918c855f09d49e382770cfa4a9a13ac63106fe4152131c607260220749dd856f078214cc05693c7025e3cec15792a6848b0a2408c813f004e0a14122856f0746181c195871907660b4c008830104c60f0437587270ece02b482d88871ec620743f980c726620ee410882f1212e045c13b82748773437c3228d4b0a520ee2169d3bb0a6509161cf8631004e0a14144813f023209143a083d5077a216c00883010dd6) (ReplayFast.packedGroup 6 0xb4e1b786f8848f0b4c123430b86824c0210ecd1104390ba62c2831a85c70f1c03541b786de06da05dc26101750b5628a868e85730d8c279429b8bde20b2121c38d0485074e14d81d2854f48449bd8100850f0c3c9e8427f887e024a137c6eb0dba4e84012426b962606cc551425d88ca1912123d0330a16448a104c6510acd080656e80cf16a106c62cc84b283531dcc9d941858c9a14aa0c0c145236e031c1a2877307220a248f58181030a1ebc0d886c717521dfc3e28c0a830b20e44188ba6830305143b981810efe1b1c0d84181828a0e441a2877323d60be414491b705fe06a40c080cf0e52061458f41b18b5e05120d4c77307220d148f5828901b506060638f2f07de2d240fc80c71e4e3eb41958b48828b00640c093b90ad606a40d88345004e09846ee814505fe073c0e49234828b05143af41d7871a0b5416886e503c21d349598240836306040d48019015606f410c85330b3e0c9c12341a98032010401293b9278a0c043e141818b7600642c3818110ae009c0cec867012106061a2858700321a5c012802704c207342a2806d028a1c9c0df860b0661058640692be82bf22540eb415da39a16ac9ec8fa2821b05fc0b88052820b05e408641018d7e11c404940f78aba1394400802281e7000c17180f70922480a069ca7703821eea03dd00702c23bda00ac68b01f2046c80340078512001c03d8093099a1a7c10287470e4e1de40df8f8d01e244fa003c07b0126133400386750cf20a2406980150b361de40df8727227e4a6408080f301d63c8c4018fec802b001c255807b01261334934800701a612642558679078a04140698289000e12a403d8093099a1a7c1e28015279221a41004105835a1ac4257808a81a7001c24c84ab00f6024c0c4859d01a618e420d81a881a719c4069815e800f0a24082800702ba166c0c083c5035a0a1c045418182ba01ec04984cd1079057608280070d3e0d2c100410580f6024c0828007083a13344258181033a0574144869f040a1d1c03d8093069609ac90f874b0362137c137415d883616740c4857d05d20574238843107f6125c28987a0833b0604003807b0126041420e859d05d202f414486cb082a487a0c0c1050b3a0f147b940078602041403d8093099a1a7c13093230e4e06742cd8817040a06fc22b84550e8e001c14487791e4642dc8a785d7030106760829323020201ec04984cd002a4b84143825d078a03049538d94802b0054004812d08610416082807b012613341e2827f04120c2c15c83170b3615f4837883b25721c9c068816b105e067414380c0833b0f140d680fd00f6024c2668189262e06743458363054e1ac4253847303fa18e431d80e485730f14008828505710c5e34f8201840a1d1c100430b8412041403d8093099a0f141a58011050e0ae6045853a841309fc082807b0126133408080df0e4e06fc303820905121de41a3913f050e0f7407980eb254e05d4761427f820a01ec04984cd001209761fe803b279108261448201864e09fa082c07b01261334082813b07fa11a202dc68b103209a402d9006835301ec0498105099a209c09d4105807604ea069c29b2899022e6b2814d018101ee21482890352023c135834b00f60414214808b0402034c3e4828903520d2c135808f0d3e0e0c10487790e8e0812104c59d0afa16a2082c28903520d2c1358429011e041403dc4cf0d9e01ec77c4201851206a41a5826b0e4e080426786cf04b9080614481a90852023c04580d3084209ac1a58105820a1b2c77c820121ad06a60d4857d099e49a2085c6b3038e19fa082c10b020906a608082890b75042e185810b2189022e214869f078a082483782050e8e0a2419381bf0e4e1de413f8fed01ce06a40458f2284ff06fc3d3426b86720cec19b832b1425099e8e382d0849711bc18b809283fb11ac0fe8092825f0ae4049401980324eec9544019873a1d0442d801906820f0c69a93c7025e027c727827f01b1006600c80270e8e0f0410240198e8e08141e082610e8e081434f8019051d08768bb806a834f0dfc0e74117805a21240138261051e10d453b848903c6045c36783d700ee0ccc0788f9b10063cea08bc435005a29dc24481e3070a009c1148261051e1a7c424814f04060eec17c834306ba0fb44078715076a087403b80f125ce1f6c3dc87e509fe099c08b8137034e1654012421d804e00b453b82030686098414786cd01b62b32101c4350912078c42482611ab20af482741af8b9a136c2ff86828217113c21b90c6815314f4049c0a901263242077c38f0dda092a049c203155a070451080930d2e45e2049c093043a03bc6358299064a024c8bc850f28b2042c01240efa2f2024c07783bf0a1e139c9cf80250a5230ca049c09322f1053e3a3839705f20812049c32904062ab405680ef02320efc9cf83570716060c01382290802078c97387db012642bc63540ef81de1dc40a740efa2f2080c556826b01de1dcc34f82050af20e3c194802d18d60efc34b871b0d5a092c1af86e5092a1bb41a282890eba1b3c3628d9b0b06227416b40efa2f21a5c01280ef06f6166c2948cc1276e1c22077d1790d2e00941358c6b04062ab41c78579069e166c1d9934f2852092c442915f01de30dc994861b0e1206bc61840ef868a0efc024864501dd0d3e1018aad0d2e09ac63583f90652)))) (q (q (q (ReplayFast.packedGroup 6 0x4c1c2c34213a266004410942478b02097205dc0bb00a6091c0e08aae848f00440dc8b1e81771e645c3826f0ee602ec145824725a6077428783bf273e2abc5e78c711992334461c818307160ebc37a8358848f2c7c1378773017606cc55740bb8b0202ec123426f85122ffa12ec041048f420c3684239862e42b20bac5c9047105761c7838d14ed0316265922480570e4c17c4007800e0314019817504ba00aa018c52108b609d2015c007018a00cc018802b088205741eb82278b5e41b4230855525b105761be8345226605d4a2c8343063a05743b880050efe120c97482850bbe153c59b81b30a522cea0aec68b07ae16bc23281f68063001c062803306fa05743188227068a05d4a2c826f08820fcc265845b08ca091c01280050efe1a649e5864b050a036c018874f1fb509be00380c5006605d412ec3d7074905760158033000e0314899817528b20d0c18e815d148229741d885970bba1c643b38a67110a0d4414f915f14da50ec530415d805600cc0408175000e0314a2c8343063a06cc56c8299076609743b8839706a215fc2d7815d15c214a456f425d95ce0b04a148adf06ce0092015c0c5068a001c019837d18962d6c3188033018a0d14003869f044e311412e826f07e6110422d84cb068605d401583b50102020c1a291330b320d441d285230d6a0f341e984e50f6a1f1c00784f70136057c0228f7484df00cc062834502ea001c137845b048e1484623426f8b5e09d429486ea84bb1a7c12e83f2844f00cc04080c5000e05d41b3844100a2089c123904704ba1e22113c57b004a1bac1cb815d0b5d014622d84570f1100ce0628345000e44cc0ba94590686089c1a8826f06c20144019839d06ae2c0c60e8c51063e4d845f6888522be462c3c0439d86ae2a32019c007018a089c137836106de0d441a2817500a244cca2c8343063a00cc1ab8a9d14a22b2c2cb8c868067001c06280330c8a089c137836106de0d441a2817500a21a2ca2c839d203a06cc05b439d800e0314113826f06c20dbc18e8175068651641a8834500a20d5c039839d016e1bbc15d8c850e32129444387d704490e7600380c500661914113826f06c20dbc1a8834502ea014434583d7229901462bd939909ba014431b436184de05d400380c5044e0d441a2913328b20d0c18e839d0b3208cc1ee85971a1629745aa836116e10f765208ad706c22b9a1cec6e52732046a1b0d1990dde21e43c8873f0e221c641ab92db16d109be0ba8007018a44cc019822704de16641ce80c5000e089c2a683d7210509be2cc9459268a0d5c59b422780660f74062800706c21104019834502ea0d0c3229211048e0f7c2c7855b0ab215f4899826f004a1bac33d8397000a16bc0ae870b0db60f2c1bc8357044e3134640867715890f7e316802487bb08cc18b834b173d0d860628033000e0d841e1c34b00490d863b89338806703141a2800702ea1dcc2d784cf075a0f0c2d584410aaa00cc96c83610ee616bc267868b07b90f0e06280070ee616bc26783450afe15ec34583c307bb21143b981f6878705d406280070ee60eb422043c18e66420a1dac18d0316003a166c2cd05290eb684183a78a9a1ccc8108522874b16642d785ab08b6382a12dc25b14810d9e2bd86ff06b716642508457061e147208bc1b3022d09ae0e3826a859f402c0c88f66854709ac0de8a4c851b2a9c0de8a508407080c18b81b304b706f452f4203862e2b6c0e38a40819308cc0648a6a806700fc0198408836b06d41988327220906d687d827f223500ce2bd8032835b44241939120819303240da812081930c5c1198b78809b1664187804d04e9031606480c5034b06f40d98aa4818b0314064813f962a071c5274121862e08cc5724117838e2c5a064c2bf000d031600382bf000e05d4909859b035a0e941e280c51bfe032418e859b0526077431285c50ad2071c55d861d158503260628175000e484c2cd8dff0c7e499c96981ad078a35641b3835b05260a340ee862503b20d1c42a82cf17f62dd45528c5f1936325465181f9015e1bb47a740c582ea001c2cd81ad078a23b49094007800e0d041a1806b018a4f3419740c5800e0d0c36e834100d602ac151831d1015001e00383a70155001e1a2802d1092032406281a5000e073c09f80271ab207e47f881211e72038c0c88116824300ec9539431018e3e642669270818b0d140168187072a517c1f091ad0082279c2a6854b0aa21b4499080c50a3e15dc04d83de81930d140168007039e0f5c09f8027023235640fc869f029e0324a2f80110f0a279c12d868b10324b3c0678fae81930f5c08c869f029e08140038027068a00b40648a770d0615b409040c987ae009c09f8345005a05d410180ad034e1a5c43f8441037e3e32003c3a70ed200b41a28619109206941a28775005a17340ba831d0d3e081437780c90ed6279c3c78123015a1a5c003887f088206fc7a243a7891a0b8e1e3851105c601048c093170dba15342a581450df615c21ced0210a3d0e0e85f832721910e06214853e86ff10a41fa437b8852105a049c44701250dbe319809286cb1114049407d80fa024a1afc4bd01250d5e29a809286a71314049434f889a024a1a5c52f01250ce621d8092866710e404943318866024a194c42f01250c9e2168092864b1144049431b8896024a18bc6350125) (ReplayFast.packedGroup 6 0x4bb4013414b873e28ac24381d513f6052c439915d050a3a04502414b8a1e28c41c9913313a215e42cd87b100a647049208a0f14522eb41428021029623b409c41d58a1e28c489989d1145e462c89989d1015a28bc2878a3110e621ec8ae87e1109a0d549a7414b829635941df859b1ad507362be860e8393016c26884cd039202ac0e582e300a5072626880ab09a212320dfc5bd0a16141c81841a7834e142c2838f92835f0ad480b41a98a060b9a0d3cfcf0a123e5a0d2ceb5064a3db20cfcf1b06ca3c0a0cdc19b1fa20cc47e4419b86360ccc7e34197832e3efc1b28fc8832f0c9c1998fc08307001c01d8df682bb1a2c09a414f9f764cec7dc413f864e3d9a09dc0db1f71048e323813481eb3f347ee83291f850386720813480830104368409d82420c5c11981b314d5024604e809081a7010c24e9266817701ac98b8144816b069409f40b1846a08bc06040a786660c9c88540999ec21cf47bc4091892611e2045c49b25e101f604c926102760362033c0db01b2019ca2c4075879648b2036d1c725aa01548e7405b816206a402bc0b10516009c04582ab00ae016c05d806d03aa08a4115822d00fa068434b80a70b22066c2e681af03f21fc43fa87eb0fb201d203ec02700da08a41458403004e0a2c03682290b3e033c14480b101160aac05d807d00b6387c3c2868b103202d2036c289051602c404582ab0176015c03680a700fa0d0c02d80db03921e5a036c0b100da279c048407d9a7a21240f686cf099a23b403e81c91d89024614580b11c3e009c048808b00b6034c05d84030dde0e2409183af06b1034e155880f0b160e543c2819f0d1620646f8406d8176016c04582ab05160a24008806d01a6060c15e86af1ba603b43878d4881a7015c34b80bb0122022c1c480270516034c2e6819b075e0b62069c0110176016c048808b0712009c14480d3057a1e3c1d78299064242bca2587d50fb61f9c11092e701c21412069c027076e02c404580910712009c02d80ad04821f6c85787e30f2a09b43a28579032e1f7c3eb80bb055a13fc15982430caa0f9403e8317044902ee02d80570122022c1c4802701620a2c26d82290176068405381ef098e060c0568222816b036c7d3405b80b602d405dc0b113ce095205ac0270516016c26d822900ae024404583890162068405381ef01ea060c2bc80ad215e1ecc439819705764d0a053c3bf00220a2c144814e80b70a2c1c3808a80af02c44f3808b055602c470f828b0512029c1eb83cf0d8a016c1cf826900ae023c0b84057882637249ea84751b364d9c02b80c0814f02440458389055602c470f828b051216c40d083bf0832034c0f180a7099a1b1c047807d1dc6471c38781ed0f9a4da2053c02701a608a41db85b10342106469e807701e202ec120842b0fb64f348ae934f0049022e05a839105160574045829d067e4542045c15d014e0a2c14481a700220efc99890411f42022a0d3c0b5014e0e7c2d88d31033b06e40c0c5371651057605a80a7004e02c414491a90b62068420c815d0ffa10ac03681f903021b3c26686cd047106060c083d7214603c47a94181a11a03c47a4415d87220a2c14e8659067e1b3c3628267096102d60538623037202d2053c0a701624c5c19e40a7867a029c1df8850817708a407880eb04824e942e840a7868a0e44048828b004e02c470f8289273e1b3c36281810452029c0f08851068a0e440ae8697109e00940df83b70b261d9c16b82d1110a1b9414b915f0f0e150c3a640a78176029c07884b1238e01da0c0c34509b6100c34b884f00da06fc393860b0b9902ee0ae822904821f8405d857907d102ee43d822902ba1d340eb86e5052e0b5c1db91c70ff612c440b880f1aea459a048c0b113ce0a2414580b11c3e02ec34f8205077602440a7d17b278e20fc6cd88ed0a964a9c3678dca817717e421e801103720e6a05ac1c10b1102c605880b5004e02ec14582dd016a0732058c0b501621a7c3b7814f2556014a05ac7730b5e02ec14580b1018e20c405a819d28b2166c3d883bf03120a243668d6b11da027c0ee81a71d6e0604755821304224fec7564181a38e07b40c082cb1d5d077605a80b114c60704029850f0ee60efc9cf81dd0d161ec414488ed0ee61a5c26886cd1bee11040fb419d8f620a2435084d10add02d605881cf033a1dcc14580bb016220c406381a7016a3af20c0ceb103021b342688eb7042a0ca412e8eac83033ac475a847f1d721b0475b81fd042a0bd475640b5851602d40ce884904de0a2c0c0426f85161dcc12685b90b6e0a047078289011e13442e940b5816a0a2c05d80b11062031c0ce87731e8d0676013828b017602c405a880f106216c420181450452102c1c292e70fb642bc09183bb0686134c0ce41cf94c606cc56e40b5816a0a2c05d80b110620a2406d8201039e0a2c06387731e5d097617a8eb2816b02d43b9825d0d9a16ba12ec0bb016a1dcc0ec80b1051620c406383171ef9084e757821b1d6d069e3b981d900f902d6058884100a60a2c0a281a70163004414480b1004e1dcc1238a0503722be2058c39501760a2c34f91330426014c3c281450162136c224852d0f060814260876f05f102c61ca828b2266084c029814519be1e1405d80b106864eec40c868b0b0e219c30880b519b502c6145814501761a7c10280b11032)) (q (ReplayFast.packedGroup 6 0x1a2c1b881e300b61f1c1b58423036b01fc39d81b486e31af402b41e3851a05bc133868b05b2001c716817b02d205140f1836b88ce0d9e28c813483c705bc345810303c50b660bf82190d8a08641eb82d886c3086417a845910250d6e1ab811680ff0d6c198807e86b742ec19390c486b31f2c09a40e18c420382016d10704fe44a2013c027005905260a4802c825304a401640d581aa00b2111c223005908be117802c83db07b4016435586b600b2028c0510059089e113802c86a70e9c0164247848e00b21a8c3ad00590d3ea1b802c806300c4016434d878200b2036c06d00590cf6291802c818b03140164335a5b200b20e6c1cd0059019e033802c850f0a1c016429f853e00b2026c04d00590cbe8e7802c86434b54016431790b200b213cc279005906c60d8802c81af035c01643118a1e00b213ac27500590c3e1a8802c82c30584016430d861e00b213dc27b00590916122802c85eb420c01641d983b200b206fc0df00590afe15f802c85db1ce401642e786e600b2172c66300590b8e340802c85bb18b401642d9875200b2168c63f00590b3627a802c8587127c01641f183e200b2160c483005908de11b802c857b1324016401f803e00b2024c04900590aee9cc802c856751640164005800a00b2157d46100590ab6a0f802c85471ec4016429989ce00b214bd1b700590a3695f802c85174e9c01642898efe00b2140d383005909be99c802c84db4abc016426ba5a600b2134d0670059099e960802c84c72034016425fa4d200b212ec7090059096e8eb802c84ab166401642438af600b2120c76d005908f62cd802c84731dcc01642338ee200b2110c4cf0059087e265802c843316bc01642138b5600b2104c5a90059081e2d3802c83e7169401641d58b4600b20bec581005905be2bf802c82d315f4016407f84fe42e2038c1690059013e0278097005a1d042ac85510b560ddc2b1855f044607243bb404f805a15641bb85630abe15442d5822302de01a4232804f02fd01a601680690e8215642a885ab06ee158c2af822303921ddc1eb817f08c201fc71587430ab20dac3a083710abe1cec39a8e831d0e3784038407f86d61d041b8949d1c6e01fc038c071062204dc15c847a80e31d04918933a80d300b42ac83770ac6157c2a885ab0446072422d807102fa485471b80691c5506ee12d81c716e905be0b782b9005a15641bb85630abe15442d58223039201c20b7c02d0ac60ddc2af85590aa216ac1b98053037605940b741bb805a158c1bb855f0ab215442d5837300a6088c0e487430e82119423082ed246206ec0ea82e5293a00b42ac8551069a16aa0eac02d0ab20ddc2b1855f0aa216ac1b9800306ea396c12f41bb8e821a1c0dd81c5838204220ddc1651b5d05be0b78d0c825f019497040bb87ee00b204dc46d025d01668b5837e80af1f1c98f402d8176015c02c839f005a071202cc1b900b2071400892aa804f1a2c2cc83d7079e016c111800905521ed404d858d004605f4a2a806504ae009a04bc6432266025a0d6c1b915b9025e02d8096833b06e436f41498afe4ada0a2c5f50cd104a6272852282434a2c7ad4119823219041a187768233002409b811905260d0c1d2817c81eb051418682f2803309ac151400980320024072c0070c81009e013812101ca046c1b7833481cb03d41998212804f009c39d81ac804f0e0c8168fb7034602da004c0e5004e04a401384cf01ca04dc0be834300120b32094c6cf09a9039609b8179026e0eb401680ba817f0c94049910c804f04dc01380bf02fa0d0c0eb92bf0175032e1a7833104fe3bea064d0c7053642e205fc0c9019600b601680be819702ec064c1370099009e09b81bb000e1fda004c01900124e9c0ea8026801300642cc8149001208f4013ce290d15002600c8599029204dc2bf876d0ea61d542d484d5001206ec0648e29004e4f2c2118522819300fc15740278306381a004c01902921db42cc857f0b52135415f92d3004204dc09484dd0c6e08249a286f70dfa032c390869520424b74072863d001211cc0f9920310ea032469480e71b0900660ce81370032015c013805907f21364130835301b6208c06e82208293081c0a48118840f4e0c10c8341040e1a2a10cd337026e0eb2104c599068204dc9a287f70585081e2bf908283ab4b042cc8137068650dc96d817d0c42098a056c831179e02b455740d5a36e03520cec0bb029200441f481c1279a052c01681d48293015c05dc5bb0176006600c832f00d6278200cc019065d05160a490588157028c1044019817600646989317033a15ac0a2802d19fa086405581bd0756081c594419da62e34c405d819d00a502fe02d81d4817702fc05d801107ce0a5205dc21f017e004405d81cb073d087e00880aa817f004405f83f7043e004417180aa845f166426e92d908c21c22116caaf038e3252115d107090244a2114c35306be333a0c2c10903660612112c2251dfa0ce487a422581260c9c7824117822e0a32111c5a5083d08867e981a32071084e0d1903484230bec0974205a1f20ce478041fd8ea613e20fcc357165107be2a48a9483db166441986e90a45028e051856683c706d4213813483c329942948a668213149c53b865f0da5041e0838109148d077602d864483af152c2a6926f0a35052e02d839f2266052ca2c83f083ab) (ReplayFast.packedGroup 6 0xa40f9858d0d2e095416e8007076a020428a933b035200cc09d8235237600e61de81f3050647c41ea804f0acd00ce28a80830b1a009c00383b504aa01a40718567024211dc048402984aa0824186846704c6191c28d40278002104412a8465061a147428d81371cf5004e000807300261a5c019802700c21044322919b0306065c01c80e3027d009e01380130012095416e80010822148499d833d09c63b9c323804d09aa1ad4322869700e6023401487232862381a014c28501b600e40cb80e30e5a0804945832b103e31dc37682f2804f00a4009825505ba0004208833d0ac21574026812906a61a5c14b821d072a0f84013408d811a0c9c85e408d88220ca41c340618256018406b8269017a1352014c0290431004e01982bf002602d418093c528aa0362044c2550b1a14541b84073807e10343e5829b001200042088647011a04d2031c2670502137426a849105cd00b60d9810880530bd40b484d4800300a40318001005a01cc1b280990c52119c003808881330954104816f04f60514190830d01ae0b6400381170346016c041862904aa03c405a917b257a4f1499d807d0e6e02620d1c0d703ba058656081b3165d045e31884c3170d040e261822c80e700b40318001005201cc00381030106001c07580f10e7a3d5403e8fb282071cf485d4073805a018c000830d01ae12dc01cc073040500b6014802d007243dc00390bd0192146439a910a8073018c000830d04aa00e428b81610a3500e628b825500c60004104816f061a00a416c80070a36147485c905f0a060bf484d90fb05ae083408d402d84aa018c000820902de00a418680d705b2001c016803908ba146c300851d05fa04dc0b082d71cf6016c08b810309de40420b0c5f106ee016c4234039800e00e402d8e2d0369027602d81b4807300e4233808304aa08240b785530aa2086416c80071c5a05ec2c68519013a04d42fd8ff523da09348b69186813b09ec06d8055851e094c4004039800e19040a2809d00aa119c0418255041205bc13d8321061a001c280815303da058428c81af03ba068c2768381106a472c1bf8323007241e20eec2550d2e09120d7d129219a1f3c850903705be2dbc5b2865b16e1068e0ee81a3035e1adc824902b08fe0b7c63841dda1b2437423f92890772333a0d7c1a3041a1adc179847f2512333c35190a683472e1c23f822b207a01f47ec8ad905be42920b0c30d03da051404e80d7000e14040a992bd023e00de2778036823f400c15a8ff6806f00dc1bf8815106e0e0204ec5e90bc241e202ac467000e0154044cfdf0a3205ea02ac05b04f6051419080d705b2001c716801908fe0dd480d402d80c6000413d8029028a0c8418680d705b2001c0048013011212dc0f6891b007a015428b802d013a08a423f805b0031027603b90cd2142404c98482ce80ff0adc0d74055861a095428d807f25ae0152031c02905b2001c030945500ca020403193c5001202741be81972066068c0fc409d8c52065c04e8365205e0aa484d409d86ca42e2000c02905b2001c0a98001010600ec0048e2d02f6027408f8fff1ffa145c1b29002823f14040b08629023e14641e487312181058613481610a3242e40ee90c682c3058485c8517217905860b0851703ce06c20b0c26921be13bc6aa84b4813b001c000817b1c5a00ec1348083001200f401482d9013a20cc28c8517042e086c157816121560b3e10684ef14c905862778160855f1cf4134910b059e42741708a9a84370ad410d8365201a3fe417082ae856b407c7fd82e1041a0abe56c81b314b9085e13482af042e3fcc1b28ff6842f42ac0c88216855f3d041b28f3c842f0abc831821720c90abe1b284ef20fe0b8454e4217842a0b8452e41dd89de077408b409d84ae02720b0c1b31651027601d82690106002401482d90e7a0152039c05b0139015687b900f1ed213bc0c88a6506562a72000c029000e14040a9808908b6119408f816121ee403c2778037070220d48e5920106fe17a403985e120d23fd488f82ab00aa00047b4416182a6140400380290e7a047e85c90c707923ffa064c00702f501ce03990f70bca4482039c5db0bb243ea014c2550052099c3fc84a0805300fc01485fd055e0582014c29b04aa047c01f800700e603248349051005200240098dff0112085c2c685bf00c6409c82282a98346085434d402984aa047c14d80c920d20b44014873720d5032612a811f07d6001c15a80c905520b44014873721910aa61f5811f000e032401f8dff06363ed486282a901c63d5a15ac29b04aa047c01f873d056a00240098dff011216342df8fc900c640cc0d18e8b213d0ad639e829b04aa047c003808108c20b441aa830d005204dc37482d72242403c84f82b5041a13c208fc03f00ca047a1bec5210c2a095435a427f84fe0c6c1be427f87060cc413f90f687070e0c88040138016004c0444387866642e21c2cf650e7a3df21c1c327222d0df6199836521e90dde12a837304890dd6277811686e71b2c10c437182d206348d0436b992a130c650436781ea2d2404c42d989ba0cd20f1c1770de6057a0dac0d7016905160a285f303c60b64003828d02d205bc13381b5208649da0dace0f05b1051616c800702f60a340b48267028a05bc10c837106ce119c0da41e385b2001c0bd828d02d2099c0a2821902de))) (q (q (ReplayFast.packedGroup 6 0x1ddca0287010cda13ec1ff845308be037c06e938b0c4d01a60648104807f090c00c82f506321dda01ec029003203a41a08777044e05fa014c03f007a01a40038028807f00f401f940505d2126c186406982fe0d1403480190eed01a614b829900d20d1405a4069805200f619a830d00d2095c16c806924220cd42aa8007014e00646fb803d017a050c39380870cce122c1b78088817b13ec380801904860cd42aa8777042501a612183350aaa084c18682d902f2079c108403f8032135400c824304de01a4a02826d061a0d148878335007e05fa054c21f050d016e06580a900b6040a054c109047a02a404e8019017a014a084c0190212032c1f84109819603560e081b9149d032e0658019012e02a404e82e310c5032e02d81cb013a02a4171927c815302a406582390a620352081c1cb0203070455240d5803228642e58a2910d634c43358a0e8197027400c80cb00a628ac0b4828c819708e404e80cb01aa070c55e826701df14dc55d40d5993a099c29b8c9a819708e404e817d051a1b72054c2410472006451881cb1945029e36e82dd004902760e48019044202a4029404f86c6013a046d05b0a0e4142039c0dd04fa08da02cc7372049010e2f4805903d1006602d801900862c540d9804300b60afc552404380e602340de801900b6010c15f84bf10160cdc0dd4019808601cc00c805b039208f40a4825d057e02740f0852915960ac4553409d838e14a464d40958486423a046c24103b1010e00c8042810f029c87e8365224501ce00c834b0087016c36e402982fe00fc6fb401984aa0b9403980290032061c0be80cb043a03541768043242e023200cc02900e6021c20381db0f56002432381f7026a08e400c8689068d0066014800900e6021c203864700e600a404381db0f5607dc11c87a3012a05e4098809d00320d7c41881a4813b1b3c0fb408785021b3c1334073810e01cc014809d0d9e024204ec0730d9e00a416c824706a204c402d835a810f1b34039c029013a021c03986530052002496b8274810f00a404e8517010d027608080ef04fd00a604e817f03920c3410c80830002104419e81370d9600a2077c4110001027614f81c904ce001c0818275013a09ac077864702021df4207409d83920272081c1c902620272077c1c900b60dda072c23d0169035e1198218817f039406b80ef0986070405f80111581035e07780d700a6130c0dc8b2e81df03bc06b87a5163d03be077836b00222abc0e080e581ca014a077c3c701de0afc0e5805281df333c1e3810281cb12e406b823d048a12e406b825f02de15a411e825d04d6032c34b802501ca130c2948ce681cb2abc6688cc901de31c206bc4b90196035c55781b3163d035e26181608197035c02040bf8396328203fc86b143101d603f90d28087010c134402b84861992002c0bf050a4c6c10c825700b619141c9845f000a483c0658075004a14c4029802b01ca39ec15685290212045e3bd8b2882133fa43978fe681cb509406cc34502fd01d602d809700e9032e12a81b1042639ec1dd81d707b101d636f807503662b0454d8a83063e298a03ac2f9033a014a002c05b0c8a086413c845f04ae0e4c0278285263602fc31482dd1182001414485550b1e1b94251824f01b201d419a80ca81b30f641dd82650dbe06cc54d93ff14c5032e98f87c72796001205fc28501b502f60b48206817701ec0b18ed2813300ec93380bb259d024e0498f0b06663c62049c339064a448a046c255048613740464091817e067a030c061064e0812046c223042501a63628645011a01a4048808f0201024636284d4811b1b1403484d504fe051415340698f1a023403483d709aa1e340349075048609b418681fc80d31b0c35e8068811b1e3408640898e2e029c8914069849604040349074810f09fc039825504ba0dcc009407d84aa090c043407381960892034c26707b60a9a030c20501263c2202ec1b30dbd01560e38aba809b191436586cd043100de000841104aa05a4168801309ba1ffc1a781f100420222016c0e5006200dc12a82d1000e0a140188097018e0ef402d80270d2e0b74000841103624e7c1c28503109200b201bc04d006e016c01380830b1a08d40038285012e095411783bd04c21a5c16e82d1076a0204000850107aa013c1bc80550352077c720879e80ab015412691ed0245015630180c700aa4cec02e802d0e623d8a02ac13505ae17aa018c04d08c20b640728037000e0a141de805b004e095416e82d1010602040008411006204a435a83032676191c25d824d012e01f439b8366809b016c01380830002104412a830d0a3a04dc014403780b60004208846105b2032409b8037006606c2016c68710862d2401686b6806f118416c805b026e140c019825505a2001c1428097018e118416c805b05ba0ef4013939f0d1621241c281e306cd00ce00980830b1a000420880270052118434b825505ba001c0a980330a36138c01b88810e0a04d201bc41104aa146c27187b7012e12e416e82d10a0201341308285046a031c05280c7026a1c140ab85d50bf6047c02a860900ba00dc85e405da15601741bd88250fa6056419581fe80ab436c7bb907b214e08345a4404d81b6082c02682010bbe1cb409a86d500aa1adc32d82ef21b6171c1958b0a809b036c7dd4033800210440098083004e) (ReplayFast.packedGroup 6 0x11f412688470286005a007c01900020014003800901ae009c1428219079e0f5400d868d001e017c9308031247e20a48cd86eb04f606fc043884900ee3f7ca12846300ea0cbc0228312806306548ee8fde801f003c032819523ba3eea007cd811b061bac00c85cf05a61c9c23e837905e2211c021800f0335006e0138001000a002410c86eb01ae01040038019003600c47e9812f0f52173a018c28500be466c93092f700621a1c0c2912e806309ec10c80c504b60b0c6f1829b03c9006e0138285001209ec10c8005000e006405f80f10036017c8cd926125ee031412d82c31ebe378c14d928a8037002400c8005017e05a4104855b0ab2009c14280f10002086437583d5079e0104003801b11021ea49778fba80373cb401d80b1018200cc1bc801b036e4c8c0d38305031d009e000800904321bac020801901ba036c01e828f00623f4c01380bf02d20822018c0eb0bbe08048ce91b90a81009e2ad85590a9600640048001000a010401e80db01ba086437583cf04f63f4c05f80f101723cb412c92f3095a012c018803f066203ec007400980020014020800700320024119828b05120e5c18880391c1e0f641de93ad0bee00f401a80270f162af201acaf903662a0a013c02716022b740928b0a804f033c0d987bf1535002600080050082001c013821f08ca002401a8393015a031c1c24035801200140138465006900fe06e80310a123e5201ac005000e47ac00c93ad050a0be4000802500820374393803480730d748ea4009804e087c00283b5009e001c1e783d503aa07cc01c803f0156002400780fb02f5002600d81d5009e001401383b5079e0f5410f81f3007200fc055836d00120a8c2328001000e05ec0c785e70612057201fc005076a001c0008019007e003c2748043247500fe07e817a80730f541e78005004e0ed40278019007e138401c800f06f2010e1188235051d00fe002802708c20cd201cc36d00520024002802708ca087c00080250082157427080ff001e02940638285003203741518001000a0104003817b061200d601e8717011100260f981d507aa0f3c002802708ca087c04183b50102013c0008041000e006400e8379006a036c97b923f050a09dc01c86870dc213a40148369030a1adc0044035800209ac1598127021e02842b380ff0dc200a42744033877a02c4141403181ba00f47e5402d82d208f415183bf039a159c00e83d50331009e00083c2802f3f7c23d81e4802714a40bb4005800a004c0bf83d7012200040bf801900260f5c10c84d508820d0c1a28005093600d414480270f5a05e421287610126005c245402782fe0f5c0008441000a07da009cb6701b20014000801304d60c4414c868b0e4e07da009c01300021c9c13c8005004e092c10f804f01360004020801902fe05e41e883cb0dce07dc9a0802d05121bdca0e83790c9e1d5a016c1f70f5a1d8429281ce804f2d9c10c82c108a605fc013806880571724a22402787960f441a183450432013c13c8001000a01bc90a91db0b8650741bc801d0546054407e8335279607da00ec09f04e6019a002c00500270d0c0bf4005801600145b382c0800b0064005800100822d9c10c845f002600740028113051200ac08a8026805706140fa4027800248fca09401d80020104009801906220acc15183bf025a015c9cf801d050a037c3e08046803b0a3c476839328562232009c0c701860a1400292850545002e00c86448003006400086450002006414f803f0d2e004c1a2800b28560f5c1e883cb04f20d840158005004e17ac088828e801700040098345001600743e083d7004f0a7c123821906c2031c22f8820803b0004009829f0d2e0f5c002401380320004013817e8013031c343825116923dd439e8f5c8003025c021830f003200040048119026e00c2000c043061e004c000841104aa090c01484dd0fde064a009c043000e00042088019006e0c3c34b801305d6031c12982850416053c39685df022e0804376801d0c6203d4019933b0a41004e021801301060204003800108220c3c34b802d050a036c07b807126763ee4071912a805b010c00c802d051d004e02180190025010e0bf8345061e1a5c1eb80970502010c05b81b300b9010e187817f068a0f5c140868b0432025c02880431e2e03b40738f7901a63f72021c69702fe025c1a28051006a0d0c1eb82f50a9a07b418782810d16083c02c80430aae2ca2028c05102f101760f786ef112101460bf809b068a0c3c28c82d90d160f5c0fb40438366298a01fc551009e0a3201ec05d005f2b043488a82805708640d88fe3069900a614b82ab003213ac01480a900d200f41c8834502fe0ae4324822701020ed4028803f09420f8c23281d500560b64053808704760a140b3814705fe1c9c0c782a3077e499c1bc82c90e2e0374044804310ca02548048f63218200bc0464095812a08545ca4043a03e3dec885907f005f00bc02140958c620e8a044d1470e7a43aa043c34507220064349818f01be0a3a01fc029007a0d14324817f072202a4034824304be0a3401f86930bc6063a01fc029007a0d140bf8081061a0cd4823824309f21c0c04a828d04be01441da8227015201a400c828502ce037417f8727031e189c1e780fb03a500f600c8295005202a41218069007e00f439382a1052e006405a829904be)) (q (ReplayFast.packedGroup 6 0x4c00580090006000436e872702160d2c00a81c7192a02bc2948037000600140008009001601ac04680590092001c04580651f0e3c7c1d080c30946094c073888d1fd1001e0028003002600440038029078a037c11b800d07fe09cc27d87551f05005e7f48f8711da499a00ac0010dba000c002800b053214a402a80368027000c135800480170104001c0090006014a004c005002e002429c80050026002400b821f00c60014000826b0e4e0104085800b0125002600080030012005200bc0010006004c10f834b06ae006436e4015800205a402c806c8027005c0024007831200160008005000d0046000803b003d00269dd807e800f000c03e89e2800301f4001800105460022000c0030002014c01380070022062418881cd00ba0f5c047804d0026026c02b82da8027000c0038011004e0004029816904be004c018801d00420efc0c481cd07aa0de41eb93cd00ba0c442488095080a449c0164013800600440008053000e01240e683d7004e0624159805d00420efc04088ed0086220c04e805b00c20b548de83588023000c03e80098002278a003c0030002017c029400380fa000c00382430301000e0018169000d000e0338087012e0024019800307220e4c0638010800700240338087004605c400183d7002601dc04c808900961c940fb401380ce0efc04282a30312008c0b8800302a6004c1428349058a2232009c02302e2000c003854d02b6019c1df808502a6004c0278189054600741bc82f703da021c04b80090066031c00882cb00e200f40238035060e2d240b280388027019c01180128013019c1518189010e008c0ad8171048601a4036804f07a6002400a8317005601ca00ac24300ce0efc00181530aba13740414009809e090c03383bf010a0624001802302a6006c0a680831aca4b2c0b940038006090c003c02300ce00240b840038006019c01283bb010a4f3415982a3062206240a98007072600541eb82f7003e00741bc4015808a0c7419d8014800f019c012831100061a2c011803f008a001c0b680ba800f019c04b8006808b1a2c03380970046001c03d40158d16019c04b802301f2005408d816d1da500fe03383bb010a4f3415982a30312054c1eb83d105ee007c8d180708007019c01293cd05660a8c188818902a60e4419f8143053a0ae42f3803f000605d46ea402580fa2ca403380970046009402281c100de291c52086310de601e476980511d9d011603e8067012e041a012c04500ce0eec01183910b660cfc14e82b9004a390436b8315016606b46eb80791a3247ca012c02500cd011619d81ac804b08cc32c402380ce025c06a809100ce0c440a980230a620092008c06706221a2c0088075008a057c0038f8081230704033801101dd00ae015832c80cf072c03e8b150396019c08040038732000c0f5809080cf019c9dd810280fb06cc04f81b913a2000403e409f808206840dc809710c501f60d081b9016a01044314019803201f4514405b8a2602740a0403b8e820162019c05b0075008e01180328013008c004409d80460dc204cc05b1e39010e02d8042812b008c0794091804604e2017c05b005d023602d80230489022e02d85a08113016c3e3408780460b72022c05b0089021601190d08107008c3584081804635aa03bc05b03f501d602d868680e7008c2b3407180b60a3a037c05b14ad01b6011821280d7020c06f800e80c7008c031406980460972033c05b0eee0af2032c05b0521018e11f82fb0355017e01182d080bb016c03182d880b3016c3bb403980b600e202bc61701c1014602d82a48097016c02b404980b601ca021c00102a900de0008c9a8033006401b401f809e007a020c297000201aa01fc3c5026500f61e281d0807714dc01d81c1159500ee0e0853715922ac432d84c3055601741c4931510f61e4c9a48a6480731a1c0e28f348047008c04b823d04aa008c06a802680470954011804101c9008e11e8863047a072c93e401b807200ec133809d04aa0a0426e824305b20aec381803d031a062c2b280230f3a01bc97285c10c2a022c00d82cd0012043201ec04f0722090c2b38491021a0f3416380aa8077099c04e8029258e062416c83ff00c500e6133804f09ba09541c88243067e0eec14e8039027a09240864039831a028a01ac45f0f5500ce12184dd010900c612a80d102d6050490c40278002052a00dc0270666006a013cd290672395a00dc3251a41004e0098170802f05a412f401387ae0862007c05b052500261eb8212800f070402e4005857e02d4000c001000a002410c86eb079e010400c8007047a0a8c039825f009209740b48099017e1c5c89b90191ee2064401782850025001e000800901ae010400c8027050a003c06680eb01c600c400d800904320f5406b8005000e000400c8fdf03ca005c3d482d3260600a4138401b8032191450d801a80631a1c06381851edd006e002808308c6002413d800100820b441978817023a00ca007c027050a002410c83d5079e035c13d8005000e006400780bf02d208242ac855b003600c432284632722205a018cfbb026a017c00e919b24c20de412d922507f64b2200dc0090032001400780bf04f6009c142806d01e208641ea80d70002001c393847d0616211c9528fb9277a44aa007c027050a002406b8001000a001c00c800f0e4e) (q (ReplayFast.packedGroup 1 0x1c00183010009001e0008003000a004c005810b002a016439386dd069601ac00680490012001c2948aba80130024005802f1e3e039c0768016801b) (ReplayFast.packedGroup 0 0x1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30465 : (runProg 6 (evenMask 217) (s30465,get4 s30465 0) p30465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h63 h64 h72 h74 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30465 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7240 u74 74),(R u1 Z5 1)⟩,⟨Z979,Z4962,Z979,Z979⟩,⟨Z1755,Z5554,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z176,Z3880,(R Z7556 u64 64),Z176⟩,⟨Z1193,Z5106,Z1193,Z1193⟩,⟨Z1937,Z5687,Z1937,Z1937⟩,⟨Z2781,Z6662,Z2781,Z2781⟩⟩,⟨⟨(R Z455 u74 74),(R Z4254 u84 84),Z7742,(R Z455 u74 74)⟩,⟨Z1395,(R (R Z5239 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨Z2991,Z6844,Z2991,Z2991⟩⟩,⟨⟨Z618,(R (R Z4591 u39 39) u103 103),Z618,Z618⟩,⟨(R u29 Z1503 29),(R Z5377 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6138,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,Z7028,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7285 u74 74),(R u65 Z32 65)⟩,⟨(R Z1010 u24 24),(R (R Z5013 u39 39) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1813 u103 103),Z5593,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6448 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4123,Z7606,(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1965,(R (R Z5728 u39 39) u103 103),Z1965,Z1965⟩,⟨Z2841,(R Z6700 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z535,Z4314,Z7784,Z535⟩,⟨Z1415,Z5279,Z1415,Z1415⟩,⟨(R Z2239 u108 108),Z5994,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3045,(R Z6882 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z724,(R (R Z4635 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1535 93),(R Z5408 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6192 u74 74),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3357,Z7087,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7390,(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),(R Z5057 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1830,Z5621,Z1830,Z1830⟩,⟨(R Z2677 u84 84),Z6546,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z294 u72 72),Z4165,Z7695,(R Z294 u72 72)⟩,⟨Z1330,(R (R Z5168 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u8 Z2045 8),Z5772,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u88 Z2879 88),Z6744,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z556,Z4408,Z7834,Z556⟩,⟨Z1442,Z5308,Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6953,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4716,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1590 93),Z5454,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,Z7131,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,Z7523,(R u65 Z116 65)⟩,⟨Z1148,(R Z5079 u84 84),Z1148,Z1148⟩,⟨Z1857,Z5656,Z1857,Z1857⟩,⟨Z2754,Z6588,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z354 8),Z4220,(R Z7722 u64 64),(R u8 Z354 8)⟩,⟨Z1369,(R Z5202 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z5809,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z6803,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4527,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1487 93),(R Z5350 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6088,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z6989,Z3209,Z3209⟩⟩,⟨⟨Z883,Z4926,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5489,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6370,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z7162 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7246 u74 74),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),Z4979,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,(R (R Z5562 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z6420,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3884,(R Z7565 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1236 88),Z5118,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1946,Z5694,Z1946,Z1946⟩,⟨Z2785,(R Z6672 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z475,(R Z4274 u84 84),Z7756,Z475⟩,⟨Z1402,Z5245,Z1402,Z1402⟩,⟨(R u44 Z2198 44),Z5960,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2995 u124 124),Z6852,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4599,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5383 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6150,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3326,(R Z7033 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7312,(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z5029 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,⟨Z2628,Z6510,Z2628,Z2628⟩⟩,⟨⟨Z256,Z4135,Z7620,Z256⟩,⟨Z1304,Z5143,Z1304,Z1304⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6714 u74 74),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4338 u39 39) u103 103),Z7803,Z541⟩,⟨(R u60 Z1420 60),(R (R Z5285 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6006,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R Z3049 u124 124),Z6890,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4644 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6210 u74 74),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3413,Z7093,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3769,Z7495,Z88⟩,⟨(R Z1121 u24 24),Z5061,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,(R (R Z5627 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z4174,Z7702,Z298⟩,⟨Z1342,Z5174,Z1342,Z1342⟩,⟨(R Z2051 u39 39),(R (R Z5789 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2883,(R Z6750 u74 74),Z2883,Z2883⟩⟩,⟨⟨Z560,Z4444,(R Z7839 u64 64),Z560⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5319 u39 39) u84 84) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6049,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6960,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4907,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5464,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6274,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7139,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,Z7533,(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),(R Z5083 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1866 u108 108),Z5661,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2764,(R Z6600 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z360 8),Z4227,(R Z7726 u64 64),(R u8 Z360 8)⟩,⟨Z1380,Z5209,Z1380,Z1380⟩,⟨Z2133,(R (R Z5821 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u60 Z2949 60),Z6813,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4534,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1491 93),(R Z5356 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z6100 u64 64),Z2329,Z2329⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7003,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z908,Z4932,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6382,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,Z7168,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7262 u74 74),(R u65 Z23 65)⟩,⟨Z993,Z4986,Z993,Z993⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z4054,Z7583,Z194⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5122,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1951,(R (R Z5709 u39 39) u103 103),Z1951,Z1951⟩,⟨(R u63 Z2796 63),Z6680,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z482,(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7762 u64 64),Z482⟩,⟨Z1407,Z5258,Z1407,Z1407⟩,⟨Z2229,Z5974,Z2229,Z2229⟩,⟨Z2999,Z6861,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z682 16),Z4615,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6158,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3333,Z7054,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7362,(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z5034 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5608,Z1822,Z1822⟩,⟨(R u60 Z2646 60),Z6518,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u8 Z263 8),Z4147,(R Z7626 u64 64),(R u8 Z263 8)⟩,⟨Z1315,Z5158,Z1315,Z1315⟩,⟨Z1973,Z5759,Z1973,Z1973⟩,⟨Z2871,Z6721,Z2871,Z2871⟩⟩,⟨⟨Z545,Z4364,Z7809,Z545⟩,⟨(R u60 Z1426 60),(R (R Z5290 u39 39) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6014,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6906 u74 74),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z776,Z4659,Z776,Z776⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6220 u74 74),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3427,(R Z7106 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7513,(R u1 Z92 1)⟩,⟨(R u88 Z1132 88),Z5066,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z1838 44),Z5636,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2726 113),Z6564,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z340,Z4184,Z7708,Z340⟩,⟨(R Z1354 u74 74),Z5183,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2073,(R (R Z5794 u39 39) u103 103),Z2073,Z2073⟩,⟨Z2887,(R Z6759 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z564,Z4492,Z7844,Z564⟩,⟨(R u29 Z1470 29),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),Z6969,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4913 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1643 88),Z5474,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2519 113),(R Z6292 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7542,(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),Z5089,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1870 u108 108),(R (R Z5672 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2772,Z6612,Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4231,(R Z7731 u64 64),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨(R u44 Z2152 44),(R (R Z5828 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z2961 60),Z6831,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4556,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1495 93),(R Z5361 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6118,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,Z7014,Z3306,Z3306⟩⟩,⟨⟨(R Z932 u84 84),(R Z4942 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1734,Z5516,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6389,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,(R Z7202 u74 74),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7270 u74 74),(R u65 Z27 65)⟩,⟨Z1003,(R (R Z5004 u39 39) u103 103),Z1003,Z1003⟩,⟨(R Z1791 u39 39),Z5587,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4091 u39 39) u103 103),(R Z7587 u64 64),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z5129,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1960,Z5720,Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u127 127),Z6690,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z522,(R Z4296 u84 84),Z7771,Z522⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨Z2235,Z5986,Z2235,Z2235⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6872,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4630 u39 39) u103 103),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u93 Z1531 93),(R Z5398 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6168 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3341,Z7082,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7373,(R u1 Z45 1)⟩,⟨Z1091,Z5042,Z1091,Z1091⟩,⟨(R u44 Z1826 44),(R (R Z5617 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2660,(R Z6532 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z283,(R (R Z4158 u39 39) u103 103),Z7688,Z283⟩,⟨Z1323,Z5163,Z1323,Z1323⟩,⟨Z2030,(R (R Z5766 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u88 Z2875 88),Z6726,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z550,(R (R Z4390 u39 39) u103 103),(R Z7814 u64 64),Z550⟩,⟨(R u60 Z1432 60),Z5296,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6022,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 Z3067 60),Z6946,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4680,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5441,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),Z6238,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,Z7125,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,Z7519,(R u1 Z102 1)⟩,⟨(R u88 Z1137 88),Z5071,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1850,Z5645,Z1850,Z1850⟩,⟨Z2743,Z6580,Z2743,Z2743⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4202,Z7718,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1358 u74 74),(R Z5196 u84 84),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5800,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z6795,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4522 u39 39) u103 103),(R Z7851 u64 64),(R u16 Z570 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5343 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6078,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,Z6984,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4919,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5482 u39 39) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3512,Z7158,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3876,Z7552,(R u8 Z158 8)⟩,⟨(R u88 Z1181 88),Z5096,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1920 u103 103),(R (R Z5681 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2776,(R Z6628 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z408 1),Z4240,Z7737,(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5227 u39 39) u103 103),Z1390,Z1390⟩,⟨(R (R Z2185 u74 74) u108 108),Z5845,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2979,(R Z6838 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4566,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u93 Z1499 93),(R Z5369 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6130,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7024,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z941,Z4956,Z941,Z941⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z6400 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3589,(R Z7217 u74 74),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R Z7242 u74 74),(R u1 Z9 1)⟩,⟨(R Z983 u84 84),Z4964,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1756,(R (R Z5559 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2578 49),Z6414,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z3881,Z7559,Z182⟩,⟨Z1200,(R (R Z5107 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1940,Z5688,Z1940,Z1940⟩,⟨Z2782,Z6664,Z2782,Z2782⟩⟩,⟨⟨Z465,(R Z4256 u84 84),Z7743,Z465⟩,⟨Z1396,Z5240,Z1396,Z1396⟩,⟨(R u44 Z2193 44),Z5954,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2992,(R Z6847 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4592 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5378 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6140,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,Z7029,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R (R Z7289 u64 64) u74 74),(R u65 Z34 65)⟩,⟨(R Z1011 u24 24),Z5019,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1814 u103 103),Z5596,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6496,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4124,(R Z7611 u64 64),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),Z5139,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1966,(R (R Z5730 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2843,Z6704,Z2843,Z2843⟩⟩,⟨⟨Z536,Z4326,Z7785,Z536⟩,⟨Z1416,Z5280,Z1416,Z1416⟩,⟨(R Z2240 u108 108),Z5996,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6883 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4636 u39 39) u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1536 93),(R Z5410 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2469,(R Z6196 u74 74),Z2469,Z2469⟩,⟨Z3359,Z7089,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7490,(R u65 Z68 65)⟩,⟨(R Z1117 u24 24),Z5058,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1831,Z5623,Z1831,Z1831⟩,⟨(R (R Z2678 u84 84) u124 124),Z6548,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z295 u72 72),Z4167,(R Z7696 u64 64),(R Z295 u72 72)⟩,⟨Z1333,(R (R Z5170 u39 39) u103 103),Z1333,Z1333⟩,⟨(R u8 Z2046 8),Z5774,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2880,Z6746,Z2880,Z2880⟩⟩,⟨⟨Z557,Z4426,Z7835,Z557⟩,⟨Z1445,(R Z5314 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2301 45),Z6032,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6956,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z789 16),Z4904,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1591 93),Z5455,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6264,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7134,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7525,(R u65 Z117 65)⟩,⟨Z1161,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1161,Z1161⟩,⟨Z1860,Z5657,Z1860,Z1860⟩,⟨Z2755,Z6592,Z2755,Z2755⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z4222 u39 39) u103 103),Z7723,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1374,(R Z5203 u84 84),Z1374,Z1374⟩,⟨(R u109 Z2121 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,(R Z6805 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z577 16),Z4528,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1488 93),(R Z5353 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6990,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,(R (R Z4929 u39 39) u103 103),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6372,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,Z7165,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7251 u74 74),(R u65 Z20 65)⟩,⟨Z988,Z4980,Z988,Z988⟩,⟨Z1761,(R (R Z5564 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3885,(R Z7566 u64 64),(R Z191 u84 84)⟩,⟨(R u88 Z1242 88),(R (R Z5119 u39 39) u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1947,Z5698,Z1947,Z1947⟩,⟨Z2786,Z6674,Z2786,Z2786⟩⟩,⟨⟨Z476,(R Z4276 u84 84),Z7757,Z476⟩,⟨Z1403,(R (R Z5250 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u44 Z2199 44),(R Z5962 u74 74),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2996 u124 124),Z6854,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4600,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5385 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6152,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3327,(R Z7035 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7314,(R u1 Z38 1)⟩,⟨(R u29 Z1056 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨(R u60 Z2637 60),Z6512,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z257,Z4143,Z7621,Z257⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨Z1970,Z5745,Z1970,Z1970⟩,⟨(R (R Z2865 u24 24) u64 64),Z6717,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4339 u39 39) u103 103),Z7805,Z542⟩,⟨(R u60 Z1422 60),(R (R Z5286 u39 39) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u44 Z2246 44),Z6008,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6896,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4649,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6212 u74 74),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3417,(R Z7094 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,Z7496,(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),Z5062,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z1835 44),(R (R Z5628 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2708 113),Z6558,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4175,(R Z7704 u64 64),(R Z299 u72 72)⟩,⟨Z1344,Z5176,Z1344,Z1344⟩,⟨Z2067,(R (R Z5790 u39 39) u103 103),Z2067,Z2067⟩,⟨(R u88 Z2884 88),(R Z6751 u74 74),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z561,Z4462,Z7840,Z561⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5322 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6050,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6963,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4909,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u88 Z1637 88),(R (R Z5465 u39 39) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2516 113),Z6278,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7141,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7536,(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),(R Z5084 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1867,(R (R Z5664 u39 39) u103 103),Z1867,Z1867⟩,⟨Z2768,Z6606,Z2768,Z2768⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4228,Z7728,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨Z2136,(R (R Z5823 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u60 Z2950 60),Z6815,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4538,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1492 93),(R Z5357 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z6102 u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7008 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z926,Z4933,Z926,Z926⟩,⟨Z1712,(R (R Z5513 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6384,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3564,(R Z7169 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7266 u74 74),(R u65 Z24 65)⟩,⟨Z997,Z4991,Z997,Z997⟩,⟨(R Z1786 u39 39),Z5572,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),Z6434,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4056,Z7584,(R u1 Z195 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z5123,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1954,Z5712,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u127 127),Z6682,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z483,(R (R (R Z4283 u39 39) u84 84) u103 103),(R Z7767 u64 64),Z483⟩,⟨Z1408,Z5259,Z1408,Z1408⟩,⟨Z2230,Z5977,Z2230,Z2230⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6862 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z683 16),Z4616,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6160,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3335,Z7059,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,Z7364,(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z5036,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1823 44),Z5610,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2647,Z6520,Z2647,Z2647⟩⟩,⟨⟨Z267,Z4148,Z7628,Z267⟩,⟨Z1317,Z5159,Z1317,Z1317⟩,⟨Z1974,(R (R Z5762 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2872,Z6722,Z2872,Z2872⟩⟩,⟨⟨Z546,Z4370,Z7810,Z546⟩,⟨(R u60 Z1428 60),Z5292,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6016,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 Z3061 60),(R Z6911 u74 74),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4666,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5436,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),(R Z6224 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,Z7118,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7514,(R u1 Z99 1)⟩,⟨(R u88 Z1133 88),Z5067,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1845,Z5638,Z1845,Z1845⟩,⟨Z2731,(R Z6568 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z343,(R Z4190 u84 84),Z7709,Z343⟩,⟨Z1355,Z5185,Z1355,Z1355⟩,⟨(R (R Z2078 u72 72) u103 103),Z5796,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2893,(R Z6761 u74 74),Z2893,Z2893⟩⟩,⟨⟨Z565,Z4496,Z7846,Z565⟩,⟨(R u29 Z1473 29),(R Z5335 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6068,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z6970 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4915,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,Z5475,Z1645,Z1645⟩,⟨(R u113 Z2521 113),Z6349,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,Z7148,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z7543,Z141⟩,⟨(R u88 Z1177 88),Z5090,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1905 109),Z5674,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,Z6616,Z2773,Z2773⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4232,(R Z7732 u64 64),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1385,Z5218,Z1385,Z1385⟩,⟨Z2156,(R (R Z5830 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u60 Z2962 60),Z6833,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4559 u39 39) u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1496 93),(R Z5364 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6120,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3310,(R Z7015 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4944 u39 39) u84 84) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6390,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,(R Z7205 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7278 u74 74),(R u65 Z28 65)⟩,⟨Z1004,Z5006,Z1004,Z1004⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z6442,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4092 u39 39) u103 103),Z7588,(R u65 Z226 65)⟩,⟨(R u29 Z1261 29),(R (R Z5130 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,(R (R Z5725 u39 39) u103 103),Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u127 127),Z6692,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z531,(R Z4298 u84 84),Z7773,Z531⟩,⟨Z1412,Z5266,Z1412,Z1412⟩,⟨(R Z2236 u108 108),Z5988,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3009 60),(R Z6873 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4631 u39 39) u103 103),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u93 Z1532 93),(R Z5399 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R Z6178 u74 74),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7375,(R u65 Z62 65)⟩,⟨Z1095,Z5047,Z1095,Z1095⟩,⟨(R u44 Z1827 44),Z5618,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2666,Z6534,Z2666,Z2666⟩⟩,⟨⟨Z290,(R (R Z4159 u39 39) u103 103),Z7689,Z290⟩,⟨Z1327,(R (R Z5165 u39 39) u103 103),Z1327,Z1327⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨(R u88 Z2876 88),Z6727,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z551,(R (R Z4391 u39 39) u103 103),Z7815,Z551⟩,⟨(R u60 Z1433 60),Z5299,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6024,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6948,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u16 Z784 16),Z4687,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1580 93),Z5445,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6242,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,Z7126,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,Z7520,(R u1 Z103 1)⟩,⟨Z1138,(R Z5075 u84 84),Z1138,Z1138⟩,⟨Z1851,Z5648,Z1851,Z1851⟩,⟨Z2748,Z6582,Z2748,Z2748⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4210,Z7719,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1359 u74 74),(R Z5197 u84 84),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u45 Z2084 45),Z5802,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),Z6797,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4523 u39 39) u103 103),(R Z7852 u64 64),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1484 93),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,Z6986,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4921 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5483 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6366,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3527,Z7159,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3877,Z7553,(R u8 Z159 8)⟩,⟨(R u88 Z1182 88),Z5097,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1924,(R (R Z5682 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2777,Z6654,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z4246,Z7738,(R u65 Z446 65)⟩,⟨Z1391,Z5229,Z1391,Z1391⟩,⟨(R (R Z2186 u74 74) u108 108),Z5848,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2982,Z6839,Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4575,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1500,(R Z5373 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6132,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3314 u127 127),Z7025,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z959,(R (R Z4958 u39 39) u103 103),Z959,Z959⟩,⟨Z1750,(R (R Z5534 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2557 113),Z6406,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3591,(R Z7221 u74 74),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7243 u74 74),(R u1 Z11 1)⟩,⟨(R Z984 u84 84),(R (R Z4971 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1757,(R (R Z5560 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3882,(R Z7560 u64 64),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1229 88),Z5110,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1943,Z5691,Z1943,Z1943⟩,⟨Z2783,Z6666,Z2783,Z2783⟩⟩,⟨⟨Z471,(R Z4258 u84 84),Z7745,Z471⟩,⟨Z1400,Z5241,Z1400,Z1400⟩,⟨(R u44 Z2196 44),Z5956,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2993 u124 124),Z6848,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4593,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5380 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6146,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,(R Z7030 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R (R Z7291 u64 64) u74 74),Z35⟩,⟨(R Z1015 u24 24),(R (R Z5021 u39 39) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1815,Z5599,Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z6500,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R Z4126 u84 84),Z7618,Z244⟩,⟨(R u93 Z1293 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,Z5732,Z1967,Z1967⟩,⟨Z2846,(R Z6708 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z537,Z4332,(R Z7786 u64 64),Z537⟩,⟨(R u60 Z1417 60),Z5281,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),Z6887,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z741,(R (R Z4642 u39 39) u103 103),Z741,Z741⟩,⟨Z1553,(R Z5413 u84 84),Z1553,Z1553⟩,⟨Z2475,(R Z6200 u74 74),Z2475,Z2475⟩,⟨Z3395,Z7091,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7492,(R u65 Z71 65)⟩,⟨(R Z1118 u24 24),Z5059,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1832 44),(R (R Z5625 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6550,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4168,Z7697,(R Z296 u72 72)⟩,⟨Z1335,Z5172,Z1335,Z1335⟩,⟨(R u8 Z2049 8),Z5779,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u88 Z2881 88),(R Z6747 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z558,(R (R Z4440 u39 39) u103 103),(R Z7836 u64 64),Z558⟩,⟨Z1451,(R Z5317 u84 84),Z1451,Z1451⟩,⟨(R u45 Z2303 45),(R Z6036 u74 74),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6957,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4905 u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1593 93),Z5457,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6270,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,(R Z7136 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7529,(R u65 Z118 65)⟩,⟨Z1167,(R Z5081 u84 84),Z1167,Z1167⟩,⟨Z1863,Z5658,Z1863,Z1863⟩,⟨Z2757,Z6594,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4223 u39 39) u103 103),Z7724,(R u8 Z357 8)⟩,⟨Z1375,(R Z5204 u84 84),Z1375,Z1375⟩,⟨(R u109 Z2122 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6807,Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4531,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1489 93),(R Z5354 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6991 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z906,Z4930,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,(R Z7166 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7255 u74 74),(R u65 Z21 65)⟩,⟨Z991,Z4981,Z991,Z991⟩,⟨Z1762,Z5566,Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3886,Z7580,(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5120,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1948,Z5700,Z1948,Z1948⟩,⟨Z2787,Z6676,Z2787,Z2787⟩⟩,⟨⟨Z478,(R Z4277 u84 84),(R Z7758 u64 64),Z478⟩,⟨Z1404,Z5252,Z1404,Z1404⟩,⟨Z2209,(R Z5964 u74 74),Z2209,Z2209⟩,⟨Z2997,(R Z6855 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4607,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5386 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6154,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z7036 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7347,(R u1 Z39 1)⟩,⟨(R u29 Z1057 29),(R (R Z5031 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1820 44),Z5604,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u60 Z2642 60),Z6514,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u8 Z261 8),Z4144,(R Z7622 u64 64),(R u8 Z261 8)⟩,⟨Z1309,(R (R Z5149 u39 39) u103 103),Z1309,Z1309⟩,⟨Z1971,(R (R Z5753 u39 39) u103 103),Z1971,Z1971⟩,⟨(R (R Z2866 u24 24) u64 64),Z6718,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z543,Z4345,Z7806,Z543⟩,⟨(R u60 Z1423 60),(R (R Z5287 u39 39) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6010,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u60 Z3054 60),Z6897,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4650,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5432,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2485 u80 80),(R Z6214 u74 74),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3418,Z7096,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,Z7498,(R u1 Z90 1)⟩,⟨(R u88 Z1124 88),Z5064,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z1836 44),Z5632,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2713 113),Z6560,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4176,Z7706,Z300⟩,⟨Z1346,Z5178,Z1346,Z1346⟩,⟨Z2068,(R (R Z5791 u39 39) u103 103),Z2068,Z2068⟩,⟨(R u88 Z2885 88),(R Z6753 u74 74),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z562,Z4464,(R Z7841 u64 64),Z562⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5323 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6966,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4910,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1639,Z5468,Z1639,Z1639⟩,⟨(R u113 Z2517 113),Z6284,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7142,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7540,(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R Z5086 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1868 u108 108),Z5666,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2769,Z6608,Z2769,Z2769⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4229,(R Z7729 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1382,(R (R Z5214 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u44 Z2150 44),(R (R Z5824 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z2958 60),(R Z6817 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4539,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),(R Z5358 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6106,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3304,Z7010,Z3304,Z3304⟩⟩,⟨⟨(R Z930 u84 84),Z4935,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5514,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6386,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3566,(R Z7172 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z7267 u74 74),(R u65 Z25 65)⟩,⟨Z998,(R (R Z4994 u39 39) u103 103),Z998,Z998⟩,⟨(R Z1788 u39 39),Z5573,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6436,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4066,Z7585,(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5125,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1956,(R (R Z5717 u39 39) u103 103),Z1956,Z1956⟩,⟨(R Z2835 u127 127),Z6684,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z485,(R (R (R Z4284 u39 39) u84 84) u103 103),(R Z7768 u64 64),Z485⟩,⟨Z1409,(R (R Z5260 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2231,Z5978,Z2231,Z2231⟩,⟨(R u60 Z3002 60),Z6869,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z684 16),(R (R Z4623 u39 39) u103 103),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z6162,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,Z7064,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,Z7367,(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5037,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5612,Z1824,Z1824⟩,⟨(R u60 Z2648 60),Z6524,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z281,Z4152,Z7630,Z281⟩,⟨Z1321,Z5160,Z1321,Z1321⟩,⟨Z1975,(R (R Z5763 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u88 Z2873 88),Z6723,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z547,Z4374,(R Z7811 u64 64),Z547⟩,⟨(R u60 Z1429 60),Z5293,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6018,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6912 u74 74),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4668,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R Z6226 u74 74),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,Z7119,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7516,(R u1 Z100 1)⟩,⟨(R u88 Z1134 88),Z5068,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1847,Z5639,Z1847,Z1847⟩,⟨Z2734,Z6572,Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),Z4194,Z7710,(R Z347 u72 72)⟩,⟨(R Z1356 u74 74),Z5188,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5797,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),Z6768,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z566 16),Z4518,(R Z7847 u64 64),(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),(R Z5340 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z6070,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,Z6982,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4916,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1647 88),Z5476,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2522,Z6350,Z2522,Z2522⟩,⟨Z3508,Z7150,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3874,Z7544,(R u8 Z147 8)⟩,⟨(R u88 Z1179 88),Z5093,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1906 109),Z5675,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z6620,Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4234,Z7733,(R (R u8 Z376 8) u24 24)⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5841,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,Z6834,Z2965,Z2965⟩⟩,⟨⟨Z599,(R (R Z4560 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1497 93),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6126,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7022,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z934,(R Z4947 u84 84),Z934,Z934⟩,⟨Z1736,(R (R Z5524 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6394,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3577,(R Z7207 u74 74),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7280 u74 74),(R u65 Z29 65)⟩,⟨Z1005,Z5007,Z1005,Z1005⟩,⟨Z1800,Z5591,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6444,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4107,Z7591,(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5131,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R (R Z5726 u39 39) u103 103),Z1963,Z1963⟩,⟨(R (R Z2839 u103 103) u127 127),Z6694,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z533,(R Z4300 u84 84),Z7774,Z533⟩,⟨Z1413,(R (R Z5269 u39 39) u103 103),Z1413,Z1413⟩,⟨(R Z2237 u108 108),Z5990,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3012 63),Z6876,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4632 u39 39) u103 103),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5401 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z6182 u74 74),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,Z7085,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,Z7383,(R u65 Z64 65)⟩,⟨Z1102,Z5049,Z1102,Z1102⟩,⟨Z1828,Z5619,Z1828,Z1828⟩,⟨(R Z2675 u124 124),Z6536,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z291,(R (R Z4160 u39 39) u103 103),Z7691,Z291⟩,⟨Z1328,(R (R Z5166 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u8 Z2043 8),Z5769,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2877,(R Z6730 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z554,(R (R Z4392 u39 39) u103 103),(R Z7816 u64 64),Z554⟩,⟨Z1434,Z5303,Z1434,Z1434⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6026 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6949,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4688,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1581 93),Z5448,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z7127 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7521 u64 64),(R u1 Z104 1)⟩,⟨Z1140,(R Z5076 u84 84),Z1140,Z1140⟩,⟨Z1854,Z5654,Z1854,Z1854⟩,⟨Z2749,Z6584,Z2749,Z2749⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4212,Z7720,(R (R Z351 u72 72) u103 103)⟩,⟨Z1360,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z5803,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z6798,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,(R (R Z4524 u39 39) u103 103),Z573,Z573⟩,⟨(R u93 Z1485 93),(R Z5345 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z6987,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4922,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5486 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6368,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,Z7160,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3878,Z7554,(R u8 Z160 8)⟩,⟨(R u88 Z1184 88),Z5098,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1934,(R (R Z5683 u39 39) u103 103),Z1934,Z1934⟩,⟨Z2778,Z6656,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),Z4247,Z7739,(R u65 Z447 65)⟩,⟨Z1393,Z5230,Z1393,Z1393⟩,⟨(R Z2187 u74 74),Z5853,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2989,Z6840,Z2989,Z2989⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4576,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6134,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7026 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z960,Z4959,Z960,Z960⟩,⟨Z1751,(R (R Z5543 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6408,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3593,(R Z7238 u74 74),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z7245 u74 74),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),Z4974,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,(R (R Z5561 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z6418,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3883,Z7564,(R Z189 u72 72)⟩,⟨(R u88 Z1231 88),Z5113,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨Z2784,Z6668,Z2784,Z2784⟩⟩,⟨⟨Z472,(R Z4266 u84 84),Z7754,Z472⟩,⟨Z1401,Z5242,Z1401,Z1401⟩,⟨(R u44 Z2197 44),Z5958,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2994 u124 124),Z6850,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4595,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6148,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3323,Z7032,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7311,(R u1 Z36 1)⟩,⟨Z1042,Z5024,Z1042,Z1042⟩,⟨(R Z1817 u103 103),(R (R Z5600 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6504,Z2626,Z2626⟩⟩,⟨⟨Z247,Z4134,Z7619,Z247⟩,⟨(R u93 Z1299 93),Z5141,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨Z2852,(R Z6712 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z539,Z4336,Z7789,Z539⟩,⟨Z1418,Z5283,Z1418,Z1418⟩,⟨(R u44 Z2243 44),Z6000,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6888,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R Z4643 u39 39) u103 103),Z750,Z750⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u108 108),(R Z6204 u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3412,Z7092,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3767,Z7493,(R Z87 u74 74)⟩,⟨(R Z1119 u24 24),Z5060,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1833 44),(R (R Z5626 u39 39) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6552,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4170,Z7699,(R Z297 u72 72)⟩,⟨Z1337,Z5173,Z1337,Z1337⟩,⟨(R u8 Z2050 8),Z5781,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u88 Z2882 88),(R Z6748 u74 74),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z559,Z4442,Z7838,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5318 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2305 45),Z6046,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3158,(R Z6958 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4906,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6272,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7137,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,Z7531,(R u65 Z125 65)⟩,⟨(R Z1169 u24 24),(R Z5082 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1865 u108 108),Z5659,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2763,Z6596,Z2763,Z2763⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4224 u39 39) u103 103),Z7725,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1377,(R Z5206 u84 84),Z1377,Z1377⟩,⟨(R u109 Z2128 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2947 60),Z6812,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z579,Z4532,Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6096,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6995,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z907,Z4931,Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5501,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z6380,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3538,Z7167,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7259 u74 74),(R u65 Z22 65)⟩,⟨Z992,(R (R Z4983 u39 39) u103 103),Z992,Z992⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4051,Z7582,(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5121,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1950,Z5708,Z1950,Z1950⟩,⟨(R u63 Z2792 63),Z6678,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z481,(R Z4280 u84 84),Z7761,Z481⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨Z2215,Z5966,Z2215,Z2215⟩,⟨(R Z2998 u124 124),Z6857,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z671,Z4608,Z671,Z671⟩,⟨(R u29 Z1510 29),(R Z5388 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨Z3331,(R Z7039 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,Z7353,(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R (R Z5032 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z6516,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z262 8),Z4146,Z7625,(R u8 Z262 8)⟩,⟨Z1310,(R (R Z5157 u39 39) u103 103),Z1310,Z1310⟩,⟨Z1972,Z5756,Z1972,Z1972⟩,⟨Z2867,Z6720,Z2867,Z2867⟩⟩,⟨⟨Z544,Z4356,Z7808,Z544⟩,⟨Z1424,(R (R Z5288 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6012,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6900 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4652,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6216 u74 74),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3422,Z7104,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7500 u64 64),(R u1 Z91 1)⟩,⟨(R u88 Z1125 88),(R (R Z5065 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1837,Z5633,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6562,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4183,Z7707,(R u8 Z308 8)⟩,⟨Z1348,Z5179,Z1348,Z1348⟩,⟨Z2070,(R (R Z5792 u39 39) u103 103),Z2070,Z2070⟩,⟨(R u88 Z2886 88),(R Z6758 u74 74),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z563,(R (R Z4483 u39 39) u103 103),(R Z7842 u64 64),Z563⟩,⟨(R u29 Z1468 29),(R Z5325 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6058,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6968,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4912,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u88 Z1641 88),(R (R Z5473 u39 39) u103 103),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2518 113),Z6286,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3503,Z7143,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7541,(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),Z5088,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1869 u108 108),Z5667,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2771,Z6610,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z366 8),Z4230,Z7730,(R u8 Z366 8)⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨(R u44 Z2151 44),(R (R Z5826 u39 39) u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 Z2959 60),Z6830,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4553,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1494 93),(R Z5359 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6114,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3305,Z7011,Z3305,Z3305⟩⟩,⟨⟨(R Z931 u84 84),(R Z4939 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1733,Z5515,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z6388,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,(R Z7177 u74 74),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7269 u74 74),(R u65 Z26 65)⟩,⟨Z999,Z4997,Z999,Z999⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6438,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4080,Z7586,(R u1 Z207 1)⟩,⟨Z1254,Z5127,Z1254,Z1254⟩,⟨Z1957,Z5718,Z1957,Z1957⟩,⟨(R Z2836 u103 103),(R Z6688 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z512,(R Z4288 u84 84),Z7770,Z512⟩,⟨Z1410,Z5261,Z1410,Z1410⟩,⟨Z2232,Z5980,Z2232,Z2232⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6871,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z696,(R (R Z4627 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1530 93),(R Z5397 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6166 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3339,Z7066,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,Z7371,(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5040,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5613,Z1825,Z1825⟩,⟨Z2651,Z6528,Z2651,Z2651⟩⟩,⟨⟨Z282,Z4156,(R Z7632 u64 64),Z282⟩,⟨Z1322,Z5161,Z1322,Z1322⟩,⟨Z1976,(R (R Z5764 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2874,Z6725,Z2874,Z2874⟩⟩,⟨⟨Z548,Z4378,Z7813,Z548⟩,⟨(R u60 Z1431 60),Z5294,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6020,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6914 u74 74),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u16 Z781 16),Z4679,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5439,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z7122,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,Z7517,(R u1 Z101 1)⟩,⟨(R u88 Z1135 88),Z5069,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1848,Z5643,Z1848,Z1848⟩,⟨Z2736,Z6578,Z2736,Z2736⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4198,(R Z7711 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1357 u74 74),(R Z5195 u84 84),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5798,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z6793,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4519,(R Z7848 u64 64),(R u44 Z569 44)⟩,⟨(R u29 Z1477 29),(R Z5342 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6072,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3202,Z6983,Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4917,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1650 88),(R (R Z5481 u39 39) u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2523 49),Z6358,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3510,(R Z7151 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3875,(R Z7545 u64 64),(R u8 Z153 8)⟩,⟨(R u88 Z1180 88),(R (R Z5094 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1917 109),(R (R Z5680 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2775,Z6624,Z2775,Z2775⟩⟩,⟨⟨Z406,Z4239,Z7735,Z406⟩,⟨Z1389,Z5226,Z1389,Z1389⟩,⟨(R (R Z2184 u74 74) u108 108),Z5843,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2978,Z6836,Z2978,Z2978⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4564,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u93 Z1498 93),(R Z5368 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6128,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7023,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z936,Z4953,Z936,Z936⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R Z6398 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3585,(R Z7209 u74 74),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7281 u74 74),(R u65 Z30 65)⟩,⟨Z1009,Z5010,Z1009,Z1009⟩,⟨(R Z1812 u103 103),Z5592,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6446 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4122,Z7599,(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1964,(R (R Z5727 u39 39) u103 103),Z1964,Z1964⟩,⟨Z2840,Z6696,Z2840,Z2840⟩⟩,⟨⟨Z534,(R Z4308 u84 84),Z7782,Z534⟩,⟨Z1414,(R (R Z5277 u39 39) u103 103),Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z5992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3018 63),Z6879,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4634 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5404 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R Z6184 u74 74),Z2435,Z2435⟩,⟨Z3355,Z7086,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7386,(R u65 Z65 65)⟩,⟨Z1114,Z5052,Z1114,Z1114⟩,⟨(R u44 Z1829 44),Z5620,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6540,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z293,Z4163,Z7694,Z293⟩,⟨Z1329,(R (R Z5167 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2044,Z5770,Z2044,Z2044⟩,⟨Z2878,Z6743,Z2878,Z2878⟩⟩,⟨⟨Z555,Z4402,(R Z7817 u64 64),Z555⟩,⟨Z1440,Z5305,Z1440,Z1440⟩,⟨(R u44 Z2264 44),(R Z6028 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6951,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4715,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1582 93),Z5449,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),Z6258,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,Z7128,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7522,(R u65 Z115 65)⟩,⟨Z1146,(R Z5077 u84 84),Z1146,Z1146⟩,⟨Z1856,(R (R Z5655 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2750,Z6586,Z2750,Z2750⟩⟩,⟨⟨(R Z352 u103 103),Z4218,Z7721,(R Z352 u103 103)⟩,⟨Z1368,(R Z5201 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z5807,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z6800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4526,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1486 93),(R Z5347 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,Z6988,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5488,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6369,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3530,Z7161,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z165,Z3879,Z7555,Z165⟩,⟨Z1186,Z5104,Z1186,Z1186⟩,⟨Z1936,(R (R Z5685 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2780,Z6660,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z452 65),Z4248,(R Z7740 u64 64),(R u65 Z452 65)⟩,⟨Z1394,Z5238,Z1394,Z1394⟩,⟨(R (R Z2188 u74 74) u108 108),Z5855,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2990,Z6842,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4584,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u29 Z1502 29),(R Z5375 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6136,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,Z7027,Z3317,Z3317⟩⟩,⟨⟨Z962,Z4961,Z962,Z962⟩,⟨Z1753,(R (R Z5551 u39 39) u103 103),Z1753,Z1753⟩,⟨Z2575,Z6410,Z2575,Z2575⟩,⟨Z3594,(R Z7239 u74 74),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30465 ok30465)
