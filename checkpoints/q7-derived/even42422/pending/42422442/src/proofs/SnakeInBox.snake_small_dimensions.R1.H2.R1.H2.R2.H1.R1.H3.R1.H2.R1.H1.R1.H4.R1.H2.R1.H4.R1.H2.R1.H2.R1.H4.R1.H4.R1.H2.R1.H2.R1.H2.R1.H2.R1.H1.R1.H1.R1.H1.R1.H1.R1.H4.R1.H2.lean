import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 774704903452196892) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 1130493675819008012) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 82472901722126) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 918821190502998046) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 864777995511398430) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 972862741730230294) (lf 1925323) (lf 1925323)) (node (lf 62129856946281) (lf 135250937036836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 810733704497758236) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 7379517380278345973806) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130533259983028262) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 1107976775717486630) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118208171548823) (lf 711652309645639704) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 1080969471202066496) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 140751985139800) (lf 6241820701) (lf 6241820701)) (lf 3178801))) (node (node (node (lf 729663413244969092) (lf 89620399390744) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 352291) (lf 819740899725983772) (lf 352291) (lf 352291)) (node (lf 140750441906360) (lf 1130534357749841932) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781959) (lf 130851816718356) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 8265105202209998159902) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 1269840) (lf 16040681615) (lf 16040681615)) (node (lf 140753663541480) (lf 15972810800) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82814444134824463330082835) (lf 864785696119324716) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 123156980039726) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401625) (lf 138004547862576) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 1108004263508508720) (lf 3416479) (lf 3416479))) (node (node (lf 7896026205551422750854) (lf 8264925054926368129048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 13690896460) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 82472499068936) (lf 14967038111) (lf 14967038111)) (lf 3506491))) (node (node (node (lf 1220741) (lf 131951059927107) (lf 1220741) (lf 1220741)) (node (lf 99517413499013) (lf 963856087936303132) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 137998239399950) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 118757322850326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 918844280247222339) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 98967589650476) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 1130494776941264932) (lf 1728595) (lf 1728595)) (node (lf 16443654324) (lf 14496235600) (lf 16443654324) (lf 16443654324))) (node (node (lf 83418980840614172431630340) (lf 1008905282241953844) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 8855355988668131672116) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374549144) (lf 1130538758749208632) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293455) (lf 1153052358839484472) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 105563317338136) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 698136016694919176) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 891787498379329544) (lf 843877) (lf 843877)) (lf 3440973))) (node (node (node (lf 13355786375) (lf 864776894858919964) (lf 13355786375) (lf 13355786375)) (node (lf 12416508069) (lf 6715398556030482104350) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 891797948303196180) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994218402152620) (lf 891795194960723990) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 918828887621337132) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106488855) (lf 1130537657895387172) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913337) (lf 135255768875116) (lf 7986913337) (lf 7986913337))) (node (node (lf 30238650343447) (lf 13422952520) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 140750777180230) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 140753998102608) (lf 3473695) (lf 3473695))) (node (node (lf 237595) (lf 123155503644696) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 1044920334828765192) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 118756651761676) (lf 7315726437) (lf 7315726437)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 10551816850382935736334) (lf 7084333436405832597532) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 828747552983023628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 130851414065166) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 783720904101576748) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 105563719991326) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1071941933532561430) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913457) (lf 11140726822) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222791) (lf 10470162460) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 7527136368864564609070) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 1130538757541249062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248813248) (lf 9076770953051996094502) (lf 17248813248) (lf 17248813248))) (node (node (lf 100615985488019) (lf 86871619387416) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 131954281152576) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 1130538761970434152) (lf 15101305037) (lf 15101305037)) (lf 3277107))) (node (node (node (lf 2483101701) (lf 94568939913260) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 864776895999770652) (lf 1400995) (lf 1400995)) (node (lf 15369609417) (lf 1130538755796418572) (lf 15369609417) (lf 15369609417)) (node (lf 7584161865) (lf 891794094777827348) (lf 7584161865) (lf 7584161865))) (node (node (lf 7453250302387237781643) (lf 1080962877555081268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 7084333445201925619756) (lf 95119232770189) (lf 95119232770189)) (node (lf 122059348295822) (lf 15570526312) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443662547) (lf 12348686392) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 1080958478233501740) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 138005084799024) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 140753326932016) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 7379508360984463310872) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 123158993305676) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 108860778528776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961))) (node (node (node (lf 1543577607) (lf 734173610880778264) (lf 1543577607) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 8855401011470265925660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503909063) (lf 1130531059349127182) (lf 15503909063) (lf 15503909063)) (node (lf 7584194605) (lf 17181098006) (lf 7584194605) (lf 7584194605))) (node (node (lf 112710479126669) (lf 13423108168) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 7896026213243641315372) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 1130504672546062372) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 16375513168) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 918834389206007862) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 1080962874132299828) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 972886381565771846) (lf 761883) (lf 761883)) (node (lf 3277079) (lf 972886377069412422) (lf 3277079) (lf 3277079))) (node (node (lf 119307280507017) (lf 109961363914776) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 16845438984) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 9076689871766028861448) (lf 1892581) (lf 1892581)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 89620667334684) (lf 11208417415) (lf 11208417415)) (node (lf 15637880999) (lf 95668115193886) (lf 15637880999) (lf 15637880999)) (node (lf 14564270279) (lf 1130534358286712852) (lf 14564270279) (lf 14564270279)) (node (lf 1080994217999302828) (lf 9076843001849941131286) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1215988393071165446) (lf 16107044931) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1369155863667154990) (lf 112161729380396) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 103366625961301253300994070) (lf 91269867372582) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852597337) (lf 17181868148) (lf 7852597337) (lf 7852597337))) (node (node (lf 47830836371475) (lf 117657408553044) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 138004547862608) (lf 2056403) (lf 2056403)) (node (lf 3227941) (lf 1153049062452035672) (lf 3227941) (lf 3227941))) (node (node (lf 1302683) (lf 6641539521041959993372) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 17181016076) (lf 7852564517) (lf 7852564517)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 95667980976156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187618913452080) (lf 85221547048972) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6912794663) (lf 82473304375316) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370117) (lf 900814488306475052) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 918821191039942686) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 16845668388) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722499121) (lf 135251071254566) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79724123619464) (lf 864777999537930270) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 109962840309806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 138001997414448) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 1044943972181000240) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 7895981166252251250712) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 1080973869248577608) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911)) (lf 3506485))) (node (node (node (lf 9463472261) (lf 100066498052150) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927599370608674) (lf 7527172387765978988572) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125358017413252) (lf 16845488142) (lf 125358017413252) (lf 125358017413252)) (node (lf 132506789388489) (lf 9002902902068126203924) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 12214362166) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 95669054717996) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770662473870) (lf 15973179502) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 900815592649981998) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 101165472284728) (lf 6510288921) (lf 6510288921)) (node (lf 3293449) (lf 8560262128882793775160) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 7084369463003828371480) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 1080987063388209236) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 129751499767816) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 1080953530968047640) (lf 2617368583) (lf 2617368583)) (node (lf 12282355879) (lf 131951865233436) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 1098963530759962638) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057873101) (lf 747680006884605974) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552835717) (lf 13691543628) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 8265006130714777223212) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544200349672429731860) (lf 1130522264732368932) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805928259798) (lf 130856380121176) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 6641530511650192507012) (lf 105562780631104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505339063) (lf 123157382692916) (lf 135802505339063) (lf 135802505339063)) (node (lf 679963) (lf 1062958374113345606) (lf 679963) (lf 679963)) (node (lf 3391773) (lf 8560262136579375169606) (lf 3391773) (lf 3391773))) (node (node (lf 119309428007061) (lf 963853888913047576) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074909) (lf 1130494775062216712) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 1071931485487497224) (lf 1925351) (lf 1925351)) (lf 3391829))) (node (node (node (lf 40133852209159) (lf 1080949679992627228) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637717129) (lf 8855247890182446678046) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125705) (lf 738675561106538518) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192090799) (lf 9076897045045469675542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956875) (lf 810731505474502680) (lf 9731956875) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 11543412780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 1130512369261789222) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338862694456) (lf 1098968476816900132) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 84023517546408279848181778) (lf 15033565280) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 3825655861) (lf 900825484228100160) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 138005084799056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227943) (lf 1153055659521900632) (lf 3227943) (lf 3227943))) (node (node (lf 10478020865789331144716) (lf 8855148809891132719132) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 140747891343368) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 9002749775282748817420) (lf 15638241445) (lf 15638241445)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 7896017197248293535772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 1130531059214909452) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 101165002326036) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490069641) (lf 1080958476085649452) (lf 13490069641) (lf 13490069641)) (node (lf 33538393350181) (lf 112160789856286) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738445) (lf 2056240) (lf 14832738445) (lf 14832738445)) (node (lf 141303419363561) (lf 655408) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731948680) (lf 10604380190) (lf 9731948680) (lf 9731948680)) (node (lf 103916265447589) (lf 1008901980485746734) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 138003205521456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 129749620490288) (lf 3227907) (lf 3227907))) (node (node (lf 7895918115861830975622) (lf 7084333434206809341976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 131954818023496) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 1130538762373087342) (lf 15101321431) (lf 15101321431)) (lf 3522871))) (node (node (node (lf 10000375941) (lf 9664364611) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 7896125283639350624284) (lf 11611185285) (lf 11611185285)) (node (lf 12027736550504451858498) (lf 137998239137806) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449976939) (lf 1153055654958497812) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 105558753960000) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 810742496564248620) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192777) (lf 16846340214) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852433461) (lf 118760544075846) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 1008901983707070510) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441666201) (lf 1130533261190987832) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244301) (lf 9003056044246666379320) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832560988180) (lf 7527136356769936703512) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 131955757547606) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 74772159791112) (lf 123709958095064) (lf 123709958095064)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 774706002963824670) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 140747891392526) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 1107967979624464406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7527046280383705464964) (lf 688163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 900814489111822380) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262711230484) (lf 1130533259848810532) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 135805122822326) (lf 134155988795496) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 810733704834072708) (lf 918844284810657864) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 8265006136212335362102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1098987171132375110) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 1062977062656868432) (lf 3522845) (lf 3522845))) (node (node (lf 972878684850667668) (lf 8265105198911463276568) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499741) (lf 1130512367248523272) (lf 499741) (lf 499741)) (node (lf 1925283) (lf 8707836055084459556872) (lf 1925283) (lf 1925283)) (lf 3539285))) (node (node (node (lf 1188989885655097350) (lf 774706001822973982) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 127554490237064) (lf 8855256897381701435422) (lf 127554490237064) (lf 127554490237064)) (node (lf 15638012041) (lf 1130504671606538262) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 11006509092) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938927759) (lf 1080947483117223960) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 1130522264866586662) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790492) (lf 8707908128071660404772) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 100615582834835) (lf 8264843990133075312664) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 8265060184905422045248) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 1071975468972752984) (lf 794717) (lf 794717)) (node (lf 3391789) (lf 1153056760107286632) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663780156267462668) (lf 6715389547731715719196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 698140415009931276) (lf 12953575599) (lf 12953575599)) (node (lf 2007269) (lf 1098955282677366796) (lf 2007269) (lf 2007269)) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 990895282651873420) (lf 7895981168451274506268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864796144030826654) (lf 747682759690207244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986815079) (lf 91268994875406) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778631) (lf 89620801552414) (lf 10268778631) (lf 10268778631)) (node (lf 3154485291) (lf 7896071241543333707806) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 1130522263792844822) (lf 1663115) (lf 1663115)) (node (lf 62129856946257) (lf 17181212708) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 918820095554846748) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 7896026214343152943150) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1071947981182058534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419248833) (lf 7969822193439333613606) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 100615582834823) (lf 7895918115857467949080) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 12885590080) (lf 12416639157) (lf 12416639157)) (node (lf 761933) (lf 1130533264412213352) (lf 761933) (lf 761933)) (lf 3211569))) (node (node (node (lf 1089541) (lf 83572547936280) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 8264961085922410414108) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1098963530625744908) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 134150351650836) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 117658348077086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14966907023) (lf 2056272) (lf 14966907023) (lf 14966907023)) (node (lf 140753663525096) (lf 16375513136) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10134659219) (lf 900814493138354220) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 7084369478396991160372) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 130852286480432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 140751984590896) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 8855401037858544992332) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 90169080578056) (lf 1826975) (lf 1826975)) (lf 3350935))) (node (node (node (lf 1351813) (lf 1335440) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 1008892084881096732) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 972862741193359374) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 129752439291926) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 109956800512035) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 7084369473998944649260) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 90170355744804) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615604) (lf 15570108496) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 86321931657363) (lf 1080962876280012852) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 112162266251316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866572952) (lf 140749837656120) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490067) (lf 9076897063737167347768) (lf 3490067) (lf 3490067))) (node (node (lf 101715094462613) (lf 900803493995544600) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 698139315229851656) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 7969885227341442498568) (lf 876645) (lf 876645)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 900809546141335580) (lf 10134610055) (lf 10134610055)) (node (lf 11208532105) (lf 7084333437505344225310) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 85222083919892) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855504637150434525356) (lf 1044917583902015510) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603750411) (lf 15033172003) (lf 25840603750411) (lf 25840603750411)) (node (lf 62126769446959) (lf 7896125292435443646508) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254295) (lf 1107975678689460260) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815065) (lf 17181802604) (lf 7986815065) (lf 7986815065))) (node (node (lf 47830836387863) (lf 112159850397772) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 112162400469046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 118757658394704) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 8707908156658962727000) (lf 3522847) (lf 3522847))) (node (node (lf 253979) (lf 131951596797976) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 1130531058946473992) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 129751768203276) (lf 7852597349) (lf 7852597349)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 783712102706954268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 1130504670935449612) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 135249460641806) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 810742501865848876) (lf 9731907717) (lf 9731907717)) (node (lf 11745452171) (lf 7527172388865490616350) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285802504266) (lf 1130534358420930582) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856716849) (lf 118758396592166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745353871) (lf 774706006990356510) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864341) (lf 864786791604420654) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 140748629696550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303352131776) (lf 1153040263003439142) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118208171532435) (lf 6641602569237720039448) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 918844280784126024) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 1071986464089030764) (lf 15101304989) (lf 15101304989)) (lf 3375413))) (node (node (node (lf 1409392645) (lf 94567664214060) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 8265006121918684200988) (lf 1466531) (lf 1466531)) (node (lf 13758963845) (lf 698140415144149006) (lf 13758963845) (lf 13758963845)) (node (lf 13282160193960349040712) (lf 81369229557780) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155085) (lf 12080021539) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 7527055302971760164908) (lf 130303739125901) (lf 130303739125901)) (node (lf 130855441318030) (lf 16846225512) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880275) (lf 118759604551736) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 11543904300) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 864790090139303988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385241) (lf 135250333057072) (lf 5973385241) (lf 5973385241)) (node (lf 3211529) (lf 140753863868464) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 7896017195049270280216) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 131955086458956) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 9127460872) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 774708756306296856) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 117658213859356) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430036103) (lf 1130533258372415502) (lf 14430036103) (lf 14430036103)) (node (lf 62129722466349) (lf 6789140491931134230550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552868493) (lf 13422362691) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 100067101294636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133055269986450) (lf 891802896575283236) (lf 133055269986450) (lf 133055269986450)) (node (lf 7986667575) (lf 16509747280) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339658901) (lf 100065222492214) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 12080283700) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 1130522267014070342) (lf 778323) (lf 778323)) (node (lf 3408153) (lf 1044943972181082182) (lf 3408153) (lf 3408153))) (node (node (lf 119309428007063) (lf 918817892505059352) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575901) (lf 738675560167014408) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 972852292208951304) (lf 1925349) (lf 1925349)) (lf 3293521))) (node (node (node (lf 13355901063) (lf 85767544659996) (lf 13355901063) (lf 13355901063)) (node (lf 15637733513) (lf 7527082316872943042590) (lf 15637733513) (lf 15637733513)) (node (lf 15638012103) (lf 1130538756333289492) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1153049058022850582) (lf 1957999) (lf 1957999))) (node (node (lf 1215997189164187654) (lf 702645114417414168) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369155863667154988) (lf 963864884029325356) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 103367511432038939215151126) (lf 137999849750566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597305) (lf 17181884534) (lf 7852597305) (lf 7852597305))) (node (node (lf 30238650327047) (lf 123154966773844) (lf 30238650327047) (lf 30238650327047)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 130852286480464) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 1153051261475323992) (lf 3309861) (lf 3309861))) (node (node (lf 1269907) (lf 7084261378811794538524) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 7305649320498383061004) (lf 15906709733) (lf 15906709733)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 7379508363183486566428) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744825) (lf 137998105182220) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 90169885884436) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004101) (lf 918828892922937388) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 7896125284738862252062) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 11141341222) (lf 15906480331) (lf 15906480331)) (node (lf 62129454063665) (lf 17181229094) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724123619464) (lf 900806796556959774) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 8265060175009817395246) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 10402529328) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 1062958370958917680) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 8264916047727113371672) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526425) (lf 13422461000) (lf 12953526425) (lf 12953526425)) (node (lf 6510338135) (lf 1099009161364930670) (lf 6510338135) (lf 6510338135)) (lf 3522869))) (node (node (node (lf 10000343173) (lf 105564056191040) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 900805693018800156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15302459524) (lf 738675560569667598) (lf 15302459524) (lf 15302459524)) (node (lf 16175145189) (lf 9002983966861419020308) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797112474035109892) (lf 900825483422728227) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 846771849111306380) (lf 7084360466799689891884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 16846274670) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 135252279214136) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 918829991159496750) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 7527172400960118521908) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 972878684984377400) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 9002983986652628320312) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 7896026202248525037592) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 15033172052) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 134149546344456) (lf 141302345490649) (lf 141302345490649)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 10200834072) (lf 4764852231) (lf 4764852231)) (node (lf 11745419399) (lf 6715389548831227346974) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874311) (lf 1130537656418992142) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873069) (lf 828744798566744086) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552966797) (lf 13690830915) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 8855301941074556616748) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 1044925283906158628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259766) (lf 134154915053656) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 702645114753925252) (lf 1008911879311720512) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955020955674) (lf 1130533262130511942) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3440925) (lf 8707908146763358076998) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007049) (lf 1008889885857841176) (lf 119309428007049) (lf 119309428007049)) (node (lf 499765) (lf 137997836484616) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 1107960283043332104) (lf 1990887) (lf 1990887)) (lf 3424597))) (node (node (node (lf 1188963496369373188) (lf 10940022812) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637880969) (lf 98966650126366) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 747682760361295894) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194343) (lf 1153056754604359702) (lf 16175194343) (lf 16175194343))) (node (node (lf 87420906365063) (lf 900803498022076440) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282405043) (lf 8855401020266358947884) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 91269867634726) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693417238545760312) (lf 140748494602276) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84023517546404981246148614) (lf 16107307120) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 138005219033168) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 1153056759033544792) (lf 3309863) (lf 3309863))) (node (node (lf 10478164980977407000588) (lf 86871887822876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 698136016963354636) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 891789696731316236) (lf 16443613413) (lf 16443613413)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 8264952078723155656732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1062934733606715404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 108861583835156) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490135177) (lf 11544059948) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 963857187447930910) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 16845832248) (lf 15906480269) (lf 15906480269)) (node (lf 141303419347177) (lf 14496235568) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731932296) (lf 783720902826508332) (lf 9731932296) (lf 9731932296)) (node (lf 101716973625493) (lf 11677630510) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 127553751547952) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 130849266335792) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551489900690) (lf 7527055291976643887128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 963882476215369804) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 1130538762775740532) (lf 1843423) (lf 1843423)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 117657408553027) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 8265060165114212745244) (lf 15369347237) (lf 15369347237)) (node (lf 12027664485213765386246) (lf 1130504671069667342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040960235) (lf 91269531746326) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 12885426211) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7896017206044386557996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884082760) (lf 2097307) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7852433461) (lf 127556637229126) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 1080959577745129518) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 918833285667848244) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622395033) (lf 1130534360702631992) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162383) (lf 9076843020541638803512) (lf 3162383) (lf 3162383))) (node (node (lf 84628054252196339615170568) (lf 864774696976515096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1466523) (lf 131956428636256) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 1044909887320358920) (lf 140752589668572) (lf 140752589668572)) (lf 3408201))) (node (node (node (lf 9597689991) (lf 774708756574732316) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 7895981169550786134046) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 738675560972320788) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057627309) (lf 140747555078166) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046286980976582794) (lf 1335380) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260750) (lf 8265042159511796252716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1071946881670430756) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 135255500439656) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810733705035423876) (lf 109960827142216) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 1130537660177088582) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 1071984262045827152) (lf 3359007) (lf 3359007))) (node (node (lf 7969822186296669536392) (lf 8855401009271242670104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 85221278613512) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (lf 3359063))) (node (node (node (lf 1188989885655097348) (lf 810737553727979550) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1044936279761125512) (lf 100066161770526) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044953874296258696) (lf 891797948437413910) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911023) (lf 127554355527716) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671497359) (lf 10201727000) (lf 10671497359) (lf 10671497359)) (node (lf 16308953267) (lf 131952938975276) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1044926383417786406) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914994790460) (lf 9076843009546522525732) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118207768879251) (lf 85772107743256) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 112163071557696) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 1130534362850115672) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 1153056760509939822) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 7084324429206577840156) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 10403020812) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 8707754992490189996044) (lf 16443547813) (lf 16443547813)) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 8117414155484147122316) (lf 8855211860285916020764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 85221546786828) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 9529851918) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 1044920335768289302) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946225) (lf 11140464678) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96217938911367) (lf 85771571331100) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 8264961095818015064110) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 1098969578946330662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248944352) (lf 9076626837863919976486) (lf 17248944352) (lf 17248944352))) (node (node (lf 118207768879239) (lf 8264852997332330070040) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 117660629778496) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241755165) (lf 1071984265065775208) (lf 6241755165) (lf 6241755165)) (lf 3244337))) (node (node (node (lf 872488965) (lf 85771571191836) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 100066027552796) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1130537656284774412) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 135249863294996) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 900818892459933748) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 123155906297886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040648847) (lf 14496784472) (lf 16040648847) (lf 16040648847)) (node (lf 7852679219) (lf 16509747248) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 918828891647868972) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 8264961099116549947444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288981) (lf 138004682096688) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 1071984262045827120) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 6715425574329711493144) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 117661435084876) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 9127198728) (lf 1843297) (lf 1843297)) (lf 3375425))) (node (node (node (lf 1105927) (lf 1179715) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1080949679992766492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 1130522263255973902) (lf 13490512007) (lf 13490512007)) (node (lf 7584194661) (lf 134150485868566) (lf 7584194661) (lf 7584194661))) (node (node (lf 112709673787525) (lf 109956800512067) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 7527091331768779194412) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 137999715532836) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 15838576720) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190675) (lf 12080775220) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 963869282075836468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 108862053679174) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 1153055657374416952) (lf 3277077) (lf 3277077))) (node (node (lf 119307280507029) (lf 8265042148516679974936) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 1130485978969063432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876647) (lf 8560181037701221892104) (lf 876647) (lf 876647)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 900805692213452828) (lf 11208351879) (lf 11208351879)) (node (lf 15637733541) (lf 783713202218582046) (lf 15637733541) (lf 15637733541)) (node (lf 12101532535098593321030) (lf 972862741596012564) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1080994218401956012) (lf 140747555340310) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 25840603750407) (lf 15033172035) (lf 25840603750407) (lf 25840603750407)) (node (lf 62126769446957) (lf 8265060173910305767468) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 1130538757407031332) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 135255903092846) (lf 7986815033) (lf 7986815033))) (node (node (lf 47832447000599) (lf 1080976070419546188) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 1008906378532257846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 127553751547984) (lf 1826971) (lf 1826971)) (node (lf 3178789) (lf 9003056061838852423768) (lf 3178789) (lf 3178789))) (node (node (lf 221203) (lf 6346391615862070296604) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 1062934733338279944) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 134149814779916) (lf 7047258149) (lf 7047258149)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 8264925057125391384604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702576) (lf 891797947766325260) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798663) (lf 17181032462) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 819749701120606252) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772016811) (lf 900806792530427934) (lf 15772016811) (lf 15772016811)) (node (lf 12249052440094493458444) (lf 1130538756467507222) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722695761) (lf 129753513033766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6420178585566483398790) (lf 783713206245113886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 8265006131814288850990) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 138001057775664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303352131776) (lf 1107986671322202160) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782145171) (lf 7379472332187444281368) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 112163608428616) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 1130534364192292972) (lf 14832738461) (lf 14832738461)) (lf 3391797))) (node (node (node (lf 2483134469) (lf 95668451541038) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 8855301932278463594524) (lf 1351717) (lf 1351717)) (node (lf 15302492360) (lf 1130485979371716622) (lf 15302492360) (lf 15302492360)) (node (lf 16175145191) (lf 1044916484390125588) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957888523) (lf 12080930868) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 8264925065921484406828) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528078) (lf 15838961772) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577880243) (lf 127555697705016) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 819750799357165614) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 138005219033136) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 140753998102576) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 8264952076524132401176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 1008923970718318676) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 118756383326216) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 810737553325326360) (lf 4764803079) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 8855446047466539712540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789254) (lf 1071941932995690510) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315497005) (lf 747680004737122326) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 112155823800387) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169870) (lf 7527136367765052981292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 1130512369127571492) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805995245751) (lf 2097232) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516071190661) (lf 1008906381753581622) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 8855401024664405458996) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 1044943975603830854) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 1062958370958999622) (lf 3424537) (lf 3424537))) (node (node (lf 101715094446217) (lf 7896125281440327368728) (lf 101715094446217) (lf 101715094446217)) (node (lf 532541) (lf 1130493675550572552) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 1044909887320621064) (lf 1990885) (lf 1990885)) (lf 3342673))) (node (node (node (lf 13356032135) (lf 1008895937198424092) (lf 13356032135) (lf 13356032135)) (node (lf 12416491657) (lf 810734799982854174) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 10403102742) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143666995246) (lf 8781713111068560949270) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87420906365067) (lf 774702708455473176) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 1008900880974118956) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1130504672680280102) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 891802890870849572) (lf 7852466233) (lf 7852466233))) (node (node (lf 47830836371463) (lf 1179732) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 138004682096720) (lf 2056395) (lf 2056395)) (node (lf 3162407) (lf 9076870059731589120088) (lf 3162407) (lf 3162407))) (node (node (lf 1269899) (lf 711654508668895260) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 1130537656016338952) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 738667310071709708) (lf 16443580645) (lf 16443580645)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 7527082315773431414812) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197728441) (lf 972862741059141644) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 91269397528596) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268844169) (lf 94563637493795) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416811) (lf 8265060166213724373022) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980237) (lf 16845684774) (lf 13758980237) (lf 13758980237)) (node (lf 132507192107241) (lf 12348489776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724123619464) (lf 86871082958878) (lf 79724123619464) (lf 79724123619464)) (node (lf 99517816152213) (lf 112161863598126) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401685) (lf 16844980272) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 140750776483888) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145159) (lf 8855211858086892765208) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 117661166649416) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 1130537662861443182) (lf 6510338079) (lf 6510338079)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 109960827043907) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 109961632350236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15302492292) (lf 747682759824424974) (lf 15302492292) (lf 15302492292)) (node (lf 16175145161) (lf 8707908119275567382548) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887797121270128132100) (lf 900825483422752832) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877763674276) (lf 7379508371979579588652) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843418185) (lf 16846323828) (lf 62127843418185) (lf 62127843418185)) (node (lf 958549) (lf 17181376568) (lf 958549) (lf 958549))) (node (node (lf 29139004465171) (lf 95667175981102) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796951) (lf 900818887158333492) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509769) (lf 1130522266074546232) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178765) (lf 9076770962947600744504) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846101) (lf 8264961083723387158552) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 16107044948) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 135249057988616) (lf 141302345474265) (lf 141302345474265)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (node (lf 15503581351) (lf 7084324430306089467934) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 1107970730014720014) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 891795194289455126) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6346382602072256233604) (lf 117653516222499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 105564659515436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308436063486623764) (lf 1130531060825522212) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 135805928128694) (lf 135254426697816) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 810733705035423890) (lf 1080969473349779520) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802102669479) (lf 7527136373262611120182) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1071965573368102982) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 1044953867785797712) (lf 3473693) (lf 3473693))) (node (node (lf 828746454143238280) (lf 1080947480969510936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094009373) (lf 828747552714588168) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 140746615816200) (lf 1892515) (lf 1892515)) (lf 3473749))) (node (node (node (lf 1188989884648439812) (lf 10469531676) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101166211170440) (lf 819741999237611550) (lf 101166211170440) (lf 101166211170440)) (node (lf 15638143177) (lf 85222217875478) (lf 15638143177) (lf 15638143177)) (node (lf 132507192058031) (lf 11006246948) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96216999387271) (lf 918817896531591192) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 137999850012710) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056435) (lf 8707755005684329529380) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546408279848181766) (lf 7379400274593406222360) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543159) (lf 918839882737614912) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 17181139024) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 8781713156148537688168) (lf 3326247) (lf 3326247))) (node (node (lf 10478164998020038606868) (lf 6420241642551826022428) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 698139315498287116) (lf 4228243487) (lf 4228243487)) (node (lf 1941733) (lf 76971183046668) (lf 1941733) (lf 1941733)) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 8855247889082935050268) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 1130533258238197772) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 118757188632596) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 810743601377476654) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 1080950779504394270) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 13288824902) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990184) (lf 15570108464) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1543675923) (lf 810742500590780460) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 138004279394352) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 17180524592) (lf 3293443) (lf 3293443))) (node (node (lf 7896026202252887867526) (lf 783709903683698712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 1008918473160163404) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 81372987424776) (lf 15101321375) (lf 15101321375)) (lf 3391803))) (node (node (node (lf 1155205) (lf 131951059927075) (lf 1155205) (lf 1155205)) (node (lf 12148056197) (lf 8855355975473992138780) (lf 12148056197) (lf 12148056197)) (node (lf 12027736542807803314182) (lf 891797947900542990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 10066722838) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049483) (lf 12886237248) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 8264952087519248678956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890756684) (lf 2097403) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16443654372) (lf 135253218738246) (lf 16443654372) (lf 16443654372))) (node (node (lf 29139004465157) (lf 11678122030) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 7896125296833490157620) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687688) (lf 1098979474550980664) (lf 123159866687688) (lf 123159866687688)) (node (lf 3211535) (lf 9003074058645175894072) (lf 3211535) (lf 3211535))) (node (node (lf 10330573028832560988168) (lf 7896071238244798824472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056371) (lf 698134917183275016) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 1071931485487235080) (lf 140752589668568) (lf 140752589668568)) (lf 3457353))) (node (node (node (lf 10134560903) (lf 783715955829489692) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 8855211861385427648542) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333810761) (lf 747682760227078164) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497500845) (lf 828744800177422358) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046286980775231620) (lf 688195) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 8855337969871575646252) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 1130534359360454692) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913385) (lf 17181769832) (lf 7986913385) (lf 7986913385))) (node (node (lf 1237015) (lf 963880281084444744) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 109963377180726) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 1107994370387132486) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 1071986461069115472) (lf 3408159) (lf 3408159))) (node (node (lf 972878684850667656) (lf 117657945423896) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 137997836746760) (lf 12953559213) (lf 12953559213)) (node (lf 1089999768121016482) (lf 9076842994153359736840) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 819744752982736926) (lf 84122371432583) (lf 84122371432583)) (node (lf 127555698213000) (lf 7379562407478526738462) (lf 127555698213000) (lf 127555698213000)) (node (lf 1679563) (lf 1130512368188047382) (lf 1679563) (lf 1679563)) (node (lf 1080995317913796782) (lf 129753378816036) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745239183) (lf 774704907478728732) (lf 11745239183) (lf 11745239183)) (node (lf 16308920467) (lf 8264952088618760306734) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 1130531060959739942) (lf 135804116164759) (lf 135804116164759)) (node (lf 208914994659388) (lf 1153055656032239652) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 87421443301511) (lf 6420178589958019465240) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 963875879145603136) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 1130537661385048152) (lf 6241820749) (lf 6241820749)) (lf 3359023)) (node (node (lf 846763051944411276) (lf 7379472334386467536924) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 16845471756) (lf 12819292335) (lf 12819292335)) (node (lf 1876133) (lf 1062926485121794060) (lf 1876133) (lf 1876133)) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 137998104920076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 129751902421006) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 10603749406) (lf 13490004103) (lf 13490004103)) (node (lf 11611234443) (lf 8855301933377975222302) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1130533258909286422) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 108862791794726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480967) (lf 1080949682140479516) (lf 10671480967) (lf 10671480967)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1130537658029604902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248944320) (lf 1153022670817132582) (lf 17248944320) (lf 17248944320))) (node (node (lf 118209782161559) (lf 8855148807692109463576) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 761885) (lf 1130534363923857512) (lf 761885) (lf 761885)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 86871082819614) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 7527136358968959959068) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1107970729880502284) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 17181081620) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 98966985932852) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 131951999451166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130856783528134) (lf 16846094424) (lf 130856783528134) (lf 130856783528134)) (node (lf 16577896691) (lf 2097200) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 94567664353324) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 100067638165556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332377) (lf 134150821412912) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 1099008059235991600) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301653) (lf 7084360455804573614104) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 8855446073854818779212) (lf 1564861) (lf 1564861)) (node (lf 53332555800657) (lf 101164197019656) (lf 53332555800657) (lf 53332555800657)) (lf 3408193))) (node (node (node (lf 1006706695) (lf 734172511369134104) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 10469670940) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 1044920335231418382) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584194637) (lf 135249997512726) (lf 7584194637) (lf 7584194637))) (node (node (lf 95118293082253) (lf 1080973869248479299) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 819749695819005996) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 16443539636) (lf 15972810832) (lf 16443539636) (lf 16443539636))) (node (node (lf 99516339626131) (lf 864791193677463606) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1008905279020630068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 138001997496390) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 1153056756886061112) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462601) (lf 8855337958876459368472) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 10402988040) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 8707754990291166740488) (lf 843843) (lf 843843)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 918820090991370268) (lf 13355835527) (lf 13355835527)) (node (lf 12416508041) (lf 8264925058224903012382) (lf 12416508041) (lf 12416508041)) (node (lf 12101460473106039095304) (lf 1071941933398343700) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1067481769849749676) (lf 8707908120375079010326) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961448981879698046982) (lf 16107462768) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369155862660497452) (lf 8855355984270085161004) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 103367511432038939215151174) (lf 140748495478820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986683961) (lf 135256305746036) (lf 7986683961) (lf 7986683961))) (node (node (lf 30238650327059) (lf 13691387980) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 12214501430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 138004279394384) (lf 1728715) (lf 1728715)) (node (lf 3195173) (lf 9076843038133824847960) (lf 3195173) (lf 3195173))) (node (node (lf 1286299) (lf 6420178592157042720796) (lf 1286299) (lf 1286299)) (node (lf 864795044384964764) (lf 1130533257969762312) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7315693605) (lf 135249326424076) (lf 7315693605) (lf 7315693605)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 8855220867485170778140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047669808) (lf 1130512367516958732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986798631) (lf 1153040261392826382) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268778629) (lf 900814494413422636) (lf 10268778629) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 109961766567966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 11007123492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695729) (lf 130853024677926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724190736521) (lf 810734804009386014) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 105564793733166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 108862053597232) (lf 1777753) (lf 1777753)) (node (lf 141303352131776) (lf 140749836845104) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615985488007) (lf 7527046284777389129752) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 1008916274136907848) (lf 106115288703129) (lf 106115288703129)) (node (lf 123160135041180) (lf 1099008059235991579) (lf 123160135041180) (lf 123160135041180)) (lf 3424565))) (node (node (node (lf 2483200005) (lf 98966986424372) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 105563585773596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13691846788) (lf 10403037198) (lf 13691846788) (lf 13691846788)) (node (lf 15638257865) (lf 1062930883168043028) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932939) (lf 12215148598) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 8855220876281263800364) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 16846258284) (lf 130856783495310) (lf 130856783495310)) (node (lf 16309182643) (lf 129754720993336) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 864786795630952494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 8265006135112823734324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287234073) (lf 1130512370469748792) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 1107986671322398776) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846103) (lf 98966247473176) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 14362001492) (lf 2056381) (lf 2056381)) (node (lf 1585320401457315920) (lf 127552476479496) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 89620398899224) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912192639614982) (lf 123155772080156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 1130534357884059662) (lf 1646665) (lf 1646665)) (node (lf 110016382146554406048989228) (lf 6789149499130388987926) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479093893) (lf 1080976068271767619) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218744414351) (lf 7896071249239915102252) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262711230546) (lf 972867689868099620) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805189939383) (lf 127557845188696) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626117) (lf 12214992950) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 117659824472116) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 1130531063107223622) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 1107994367903793222) (lf 3375389) (lf 3375389))) (node (node (lf 119307280490633) (lf 112160387203096) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 747682759421771784) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 1062924286098538504) (lf 1876131) (lf 1876131)) (lf 3375445))) (node (node (node (lf 1122313) (lf 1080953531236483100) (lf 1122313) (lf 1122313)) (node (lf 15637880997) (lf 7896017198347805163550) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906183) (lf 16845553686) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194347) (lf 1153052356557783062) (lf 16175194347) (lf 16175194347))) (node (node (lf 96216999387275) (lf 783709907710230552) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691421747) (lf 1080958476085788716) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 891803996086911014) (lf 135804250415315) (lf 135804250415315)) (node (lf 7047159865) (lf 972867685371478052) (lf 7047159865) (lf 7047159865))) (node (node (lf 47832447049751) (lf 14362476630) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813337) (lf 131953610063926) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 134150821412944) (lf 1663131) (lf 1663131)) (node (lf 3211559) (lf 9076897081329353392216) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 7895918118056491204636) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 1130538755527983112) (lf 4362592287) (lf 4362592287)) (node (lf 1908965) (lf 7969732107153134878732) (lf 1908965) (lf 1908965)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 810733700471226396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 1044920335097200652) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 9932505108) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 1080958479508570156) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 8855355976573503766558) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611405) (lf 1269808) (lf 15906611405) (lf 15906611405)) (node (lf 141303419363565) (lf 13288128560) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731948684) (lf 1008893187614048286) (lf 9731948684) (lf 9731948684)) (node (lf 134702322573477) (lf 963865983540953134) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603545) (lf 118757658394672) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 127550328799280) (lf 3219847) (lf 3219847))) (node (node (lf 6715326495144419672198) (lf 94568200896536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 123158724870216) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1108016360619688046) (lf 6376054815) (lf 6376054815)) (lf 3424567))) (node (node (node (lf 1122437) (lf 112161125957708) (lf 1122437) (lf 1122437)) (node (lf 12148121765) (lf 918820091528314908) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 85221681004558) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 9076843000750429503508) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321394720907) (lf 105558753935395) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 7527082324569524437036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 16509747227) (lf 62128917192781) (lf 62128917192781)) (node (lf 958517) (lf 13288210502) (lf 958517) (lf 958517))) (node (node (lf 29139004497941) (lf 963865987433283630) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930791) (lf 8855337974269622157364) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 1130531062167699512) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 1153040264211398712) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846089) (lf 100065759117336) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056383) (lf 123159664394326) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 17180983304) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (node (lf 12282290311) (lf 7527046288075924013086) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745223) (lf 1130538755930636302) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057823949) (lf 1062931982679670806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7526974222789667537028) (lf 131948912214083) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664260774) (lf 7527172396562072010796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879316) (lf 1062939682415673380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1112522164304265398) (lf 17181638744) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 810731505810817156) (lf 12886081600) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669463) (lf 864791189650931766) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1130534361642156102) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 140751984590928) (lf 3490077) (lf 3490077))) (node (node (lf 972861642219094152) (lf 10201235480) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499757) (lf 891797947497889800) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891)) (lf 3490133))) (node (node (node (lf 9740205143286557491204) (lf 774708756708950046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127555698213028) (lf 8264961087021922041886) (lf 127555698213028) (lf 127555698213028)) (node (lf 14564270217) (lf 137998776008726) (lf 14564270217) (lf 14564270217)) (node (lf 16175194287) (lf 108862657576996) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 83572548075544) (lf 9731956871) (lf 9731956871)) (node (lf 16308936883) (lf 8855446056262632734764) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 972868789379727398) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056427) (lf 8707836070477622345764) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 7895909108658213191704) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 7896125303430559924288) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 1130533263338471512) (lf 6510321741) (lf 6510321741)) (node (lf 3375405) (lf 9076897090125446414440) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606860) (lf 6641602571436743295004) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 1130484879725854732) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 972854491231944716) (lf 15906676901) (lf 15906676901)) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 1071941932861472780) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 900815593925050414) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 10603888670) (lf 59926672416781) (lf 59926672416781)) (node (lf 13624729743) (lf 16845946950) (lf 13624729743) (lf 13624729743)) (node (lf 140753663541484) (lf 15838576688) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3422724115) (lf 819749699845537836) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 8855446057362144362542) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106505241) (lf 129752774836272) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326211) (lf 1062968266563715120) (lf 3326211) (lf 3326211))) (node (node (lf 7896026205551489900678) (lf 7895990173451506008088) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 1080976068271833164) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 666607514862911496) (lf 1827031) (lf 1827031)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 131952335257712) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 112160655638556) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 85221681266702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 108861718052886) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093899) (lf 12885450816) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 8855247897879028072492) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 747687708499165220) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 134706416615604) (lf 17181491270) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801187861) (lf 98965710864436) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 8265060178308352278580) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159866687640) (lf 1130537659237564472) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244303) (lf 1153051259327840312) (lf 3244303) (lf 3244303))) (node (node (lf 10330573028832560971784) (lf 8265006119719660945432) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1400987) (lf 1130480481410842632) (lf 1400987) (lf 1400987)) (node (lf 140752589652184) (lf 140746615554056) (lf 140752589652184) (lf 140752589652184)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 810737553593761820) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 94568603549726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 828747553519894548) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080994218402152652) (lf 9076626829067826954262) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7527046286980976582788) (lf 14362632278) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416622125) (lf 109962706092076) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254343) (lf 1098968479434702884) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913369) (lf 134156257230956) (lf 7986913369) (lf 7986913369))) (node (node (lf 17044108140563) (lf 1080973871396290632) (lf 17044108140563) (lf 17044108140563)) (node (lf 7010591510958326464662) (lf 918834385179476022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1130538759688732742) (lf 1827027) (lf 1827027)) (node (lf 3440927) (lf 1108019656671526992) (lf 3440927) (lf 3440927))) (node (node (lf 972878684850651272) (lf 8855446045267516456984) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559197) (lf 1130522262853320712) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1153056753664835592) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 9731907719) (lf 918823944785068062) (lf 9731907719) (lf 9731907719)) (node (lf 127555698196616) (lf 7527136360068471586846) (lf 127555698196616) (lf 127555698196616)) (node (lf 13758980235) (lf 85222218137622) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 134151425392676) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 783712106733486108) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 98967723868206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 1062940781927301158) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914457788476) (lf 828753594659766310) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615985504407) (lf 7084261376612771282968) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543129) (lf 1008911876090396736) (lf 4362543129) (lf 4362543129)) (node (lf 761941) (lf 1130538760896692312) (lf 761941) (lf 761941)) (lf 3457327)) (node (node (lf 990878240020267148) (lf 7527046286976412385308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 738675560435449868) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 8707836057283482812428) (lf 1892455) (lf 1892455)) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p30186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184482b50dda17e197a86dc0fd023143663a8875ca1af129408c50d583f60562868c04121a1434e10f8611049d434623a8432a0d3087c0d5833920d201e2867c2c30499433639987a30f723d0a865c4230c1a137c21f5047a08e1dd2864c7e70ee5431e30d8fdb218b175c33e50c3a07e1fd2860c2c5049942fe2eb86bca08f1e8c3dc843c8a1711b482345098a12157c28550bd8d4e17e42ee50bb8a86110429f50b98bf2412285bc341215137b601480251bd9139630684e5087d1cc63f38730a16b18841b3c06108990d961b283b106cd42ce018810f1e2d40b610e902ca153087c85450b1833a066c00880fb01391cfe402873ea15f13dc22650ad801a0662855c21f049a419c03b50a98c0e0154127432f90021d22195c32f07520caa755c59f0882140a70cc59b0b752ace1e683d71565067e0cf8e1903663aaa0cfc1b1036e38720cdc19f002e066a853cee91d060c347134da39b3a36cc1868da2a14b0fbc2ca90228d8f11f425446c182460542334c6c70b9a1b02332c01b017e3e822e5c6690b961992851c8190ef7200c3bd50a185060b3284fc5fd0489427631d867ca137028c06a4351820200821a6c351069a0f1284cc66b094d097e1ff840104bd425e1fe835ea12b048c0cc50938b92172c33e47fb8f461fea848c7130fe908ce10e802d054208ca847c12302ad4236051810c9e37167c2b84f178146036236cc6a70d851b5636a85d30db11a0678c8f1b0d023c5a7dcc1e91f7215c2845c5f52113126c21a5087844e188c12f50858b1240c2841c3f9200942062aa8559094d16fe2c48434842f168c10b45bd8b7e15542de479790121e5a83fc6cb136d41f62fc84348433100410c420383ce080a83dc59d0b7141e605180d6a0ef07b40f380d6a0eb08a41438020a0af013482b50739f0a0e4c0a850718676093a837c3f9082d3dbe07b81188f631ca4389c7130f6210f27a1c611087b108c21e4f359e861bac3748f349e873d0c3778f6ea0db108c02c843e9e630bcc1e246e18dc21b7c798506b844e187c2ee5069849e419e7ca872889e304ac27884caa0cb11e431b50638d6e1ad449f506180ea1d9e3b3880f0e551e164028784a0bf18ac126905d9f2a1fd23e5c7e70f95416e4068780a0b340fc3e35057884610f403a90558f62203439450538dba35ca828c46108a62f62827c05b09514136267904b902e1f4e40487d2a09311dc823c037086541162ee86f50d5615c2817c5f30d2e197c24b849309361984822902f0e0d40ce23a8636a05f40cc2d986c70d7a1aa41da83bf205d411634b8704a05f0f748178fd690270fb4204472190261c843f585aaa0870f2c2054807902e1bc4391c723100d41062bc86f88873108c21c503f901a1ec281ec005016940ee10e8232a073016c03084a8a06f184c31b46a98dea1aa281ac7390ed140ce38290318b3616e2817c31d05651aa63548570a05b0c1c2f2802f046940ae14280a70219037e091815281b7036c00780de9f330ffc7cc5023a04616aa814c1e307e60584106501587da4052813c3d70c9a1bfa812c5ad20471034810c7ef0fe21eaa3efc1e9042d10862ba85230b51056e27587df0ebd05560aa801102b5107e21083a7083d407e020842e8e2f1cac38ac00b0e2e1c523a6c8090e9940762f7842ca0371794119501989ea1132782c2fb07893c0e78186e31e093c2637786e51e11405e1798360a02b0f34206501382460672808c225008600823ffc80d0ffd31366278c4d0ae1403e3b187f6a00f17f402184308ec7203c3b34125824a0f12054c1ed01511c9e3b185ad0e4e1fca3add0070eb54036113825ea01704a40cb500982160b6a803c81f0fd1401614282daa007129475b50019fee16b210cc5a303d2042c10c4ff583ce3fd27ffc2270c4a097a7fec3df08391ce640287389fe7079c7f9474590021d123fec8050ff93fee35386bc8f271c9c3c947db903e1f6a7fcc7510fd51de640a87789fef3e3c3f547df8e461f7a7fac58d1fe70f7c10147258b1a1c927f8c78f10121d4a7f7c2851f753fb635b83d30df93fae31d86609fd30a1416b4fe78c2a18da7f2c2850cba08ec15a4fe38b921b4a756cead0dd21bac7554ead9d5a1bb47674fe19d623b4c3778ed89fbf104440d4fdd8156190c7e64fdb8c361b4a7d7c3d51f5d3f667c78fc69faf0f7420b4fc787a23f1a7eac393082d3f4e1c78f829fa3033c1014fcf845208ac1e24fcd850a0ae27e5c3ab05ad3f2636f86dd1d9d3f1e2c38fc58d6e1bf27e1c3eb1f3d3f067d2840a9f7f1e9c3a8c8150ea13ef67d284089f7708dc1f082b29f7304ac10b478d902a1e327dbc5150986134a7dac4c309d53ece068824105753ec632482a49f5f161c32486fe9f5b0bcc7d5c28507c20f127d4c1e10b0e07d27d3c13103713e967c787a69f470f8c0a582009f43080c0ff83e302ad3e7e17783469f3b0e2c0ee4f9b8b0e1bf27ccc1e902fe085a7cbc5f908653e56406876c8f5b1c9c3d6477f90061dfa3bec81f0ef93e4e09180209f2307a410c4f8f902a204a7c6c7a51f17207c3ad4f8981560ae27c3c3a906c13e161c68f8387b6105a3abc3e105691c960f380d307ca080a208c7250ead08060f38200881f10441cb840e9f0307842bd83cb03e93dfe0f1859507de08322d8c09b03bd16be2d885450b5d3df632083bf0ae1) (ReplayFast.packedGroup 6 0x1d28d7c4f708d23c0a3fdc7fb00e946b62fe8043086513ce27984ed0ae144563009114a35701047cb51a9890e40728d3c5e9231146962358432894717bc8c7449f893e128a860c60b2181468e3cf872ca3430a6c05a519d861246728cfc5ed0c6d46762f48234a33718248ccc02520ad465e1798362a32b182c02582c9232701d48c8d0670499463e2358430a31b1a4c229862a8e6b1c4439a80b4a317016c08781c901394626016829b2075461e1838234a30b015419c824ea30705ec09751818ec61fdc315517f8bde142a2afc55f0b7145f602c8611218145ee8a68764a2f319fc31b51398c2644e20afc15f0e21244e4ae88f302c6244a8bbc037085d45d62cf90f2a2e7167c28151718b461f7a8b7c14b22db0f8c2c68200a2d7169438651698c2201641628774a2cf196c34e45df8c0a114c21e87b5207e1e7c3fa85dea2cb0b4c8b1c61f2019170e09185c32129442602b910885570e2420b40a5855618f40525161890e197a8afc3f70831416e02990e5058e416a8aec2f30649456e14685dca2b315942b784a8a2af174432f40a5814a0a3a7bec3fb1ef925a628d852512d145563a88f80a2a70eac10151518bea10d287ac05521e9445621e86872229453e3fa914da07e3d0a8a5cf95049d177e25d862b090e177a38cc71901d5452601b91478bde10c28a2c6770955450e2b085baa2830f7c100513f87f6084a2efc5df086144f61ff8212a2770bd409751398d3218da39fc22700411c6639f8718a26f15842dc51358bea4462858c03700c242c2899c037226317bc219512f88fe02a288ecccb199a15c2883c5a3042944060289106a19f181c12650c98c3a1132858c44d0b9210ca855c6050d2610f482c84be8eeb1dd47a14ef98d261a4477c505f8abe159c25450338906008273bce7b08a639da817c0b70041406e381841e9fc316747c84fd18b1607fa3bac7b90eea09327e1c59b0d8d3ec63a2800a9f4306640ce83ff1efb168c7c84f098bd618da781c62508993ab630b844c903f40c42cd911c902b018c858480f809642aa406c1e71f412026303905e900b1784880480380b24322400c63b205d1fc67848f028fdf1bdc7be47e787ae3ec23f2cead1fc11f8e02590ce89cb016427246e18dba1b823f0c21d20351f5e2f7903283eb07840fa420983c60822107c1e3041d1f262c68fd084630874118422f843a08ba11ac21d046907de0f081f683f307840fc41f183c207c20f9c1e103e51ebe1b68fc28423078c108420d83c60832105c1e30415092610f8248887f108c21f424d843e0932125c21f04951e663d787988eb31ebc3ac41218fe204823e2c7f10fdd1f0e3f887d68f471fc43e2471f8f461c7a399c7a30e651c763f3871c8f6f1f9c3db47418fce1d023dfc8030f851ef640187bc8f1f20243c74789902a1e2238dc8150e351e8640a87be8f3b207c3ce4795903e1e52178c80105e11e7e40287c88e6f203c39b4711901a1c422a9c7e50aa51e763f085528f131f8c2a943a58f420e923a1c79f07491c6e3ce83a485e31e2417841218e860482005c71b00151c6638c800a8e231c44005471d8e3a002a38fc71f001544b62eb8660a1cb014c872512b8b1641ea869c05921a5097e113825ea13f089484f42338bce08ca7a1c0591e853f5e1fc8fd6825f07ac09746b18dea1ac2147c229051d07f60f381fc83ff079c0ff420583ce0812122c2250489190637b864085ff08ac17f421583d2085210dc1e90435084e0f482129f370f647cd44af8c4212ba7ffc06d1ffd44a61dc83b306c119b60bb80208b8703b401042bd8b8619b215bc2b707560af2893c559095944962fc850aa24704c40ec512181fa045a85ac47109ea42d288fc555223b156425450e78bea439a7d6c3fd1f591dd63d18774a2370d241e2511988fa127288bc59f0d8d417e10f82c50d12417a82ed05d0c55411e3029046a12318148485115a18618aa889c47d094d19962c686648fa320543e844079f7e101a884c423221144460938570849f087c12750f5843e181c87a47b18c0a1ec2887c5f31ff54436302843ca217040c010510989c210fa860c21f2181441e30390ce8d871a9c2fc86c2a20b18ec32f47fb8e661fec31551038ff61cca880c68f0c5543fe08e81a902e513fe833807289f713fc27d50af80d642ba251c4a30ae112be03585010899002600480ea895712ac2b084ae8e77203439d476d8eda0b9a174c21f05d143462f790d08f3700f42194749903e1e6c1d2472f8e92200439750e38c2e438a867c21f219d43f635386d0a193138486446638bd618ec34a8662a1f71ccc3d187b90877108c21d50c988461844864833921a543e60e780330139432e02c90caa193432421f505b81d61cfc3da42e9849a0ba43b6d05b0ed943de1d582d48e8f20343a350f58672093a873c03d21cd432e86590c900f143368668076a1e711f42564079843e01e2878c6390c9d43be26d86d4842f085c84650ed823a05ca857c61708de42ba875c5d500410d2e1a583c489cb108c1a084e521a6432686487b6a1d317ac01e846b21cf126c2184499893212542b850e38bde438a27dc4fb0ae1406630a846f20314396304843ca0e3170482b4003800603aa361c31f0d8501ee00d80dc80f3183c838400180f2000403d50e388d618da0e1c1c320254386055811aa1bf)) (q (ReplayFast.packedGroup 6 0x4c1d683bf057215bc0f385650082318c2538fff0fde28140578071089e11ac8da8d6480e322640f38a050e622b747818cff132a04cc038871c99ff068c0c38073009231fa3f7c62518c615742b2856f0ad61fbc1d683b507761a7413485ef0c6a3ab469883250bba0c1c0d886cd24f2262a66bc5952551330e62683ad077e0ae411f92e31962306c0118bff177a179c81d87651f2a330c601804b2181330e3428bff0bce008c81d87630fee1d943a38cc3182e09a46048bff075a0eec0208bf5064a0c1c5604cc38c0218ac227845b08c6303460a8041235e3c0c7ff8bf517f2136c1988049034a43b2626c037047d1cfe16382e68e2704e44c7423f83d607b4808823f075a0efc15c81eb076a07b438992dd189a1cfc16b4c4d983607ac0f692d3189a330c6c582c50e7e33fa661d2d31aa207ac0f684891ad60b1439f8cf2989b4b4c0f581ed183e0b1439f8c02983731349688c1a989b0a6c14f8cd697cb2f9416382c31a052f962b785650aba15ac61a82c518991c4e1d683bf057215bc2ae8d1f0e26301211fc3ad077e0ae42b7855d047e347c60292e30e27127466182a11aa21224689423f83d607b480881eb03da008411f92d70b9e15bc2b292db095108fe5f283ad077e0ae496b856f0aba127425281eb03da08fc14f8d51091240446798d45004239e430880590b9e08cc2188765089e1c4a11fc1eb03da07a4608869125c62ffc14e80210bb6173c2ea85d9112e10c433b823f01320432971c1eb03da4042970d06700e94b7e1f7840a9aa307ac0f6889300412f961d683bf05724b5c0f581ed19fe008411285cf25b635443088c1b044a335c14d802d0b9e4b74218844f1052415c04c8be4a5bb15bc2ae849ca5b715bc2ae92db093a10c296dc46d08d609e296cc09904f14b5e0f581ed0e7d4b563029056a5a707ac0f6888900414b4614e8bfea59f058c10552cd816207da965c25125930e2c13e423f8c6a09e41128021047e1772963c6510cae1772962c5791f821bfa8a2c44102164512961c229044e0b52960c57b24154afe0c5819100414af62a18508a5270c8c94952bb85160b6a95cc3ff0b42064c3ef52b78b262e1295ac3ff02fe084a959c5a103020852958c5a103021f7a957c3ff031e084a956cff90b554aae2fc91ab0866033c10252a9841e4a9e3ad85aaa54b165454452a384a20b62950c0f7089612aa2e8c5c90ba2199c34e529f80fe046294ec4f309514a6e833824ea533130c28b84d2a52f15542ac9262a52b025408d52938bf6091216ec38b04ae09d216cc2dd07660b6293ac3e324e94a4607e867705b5409e2bb9219204d44a689482d6a51f17c4122528d9f1e47f2945c58b1f454a2606481fea50f0fe416b52858af23fb2941c4c7025d4a061fc8fd4a4ff112c363527da4ca2c4293dc2e10506192c05882a4a4bf497c40b5279830e0d8a93bc483015149d60a581fca44304c4910527387f23f4a1d1c3d523e21aec3ac881d074543162e990c4a4e3160c37f526f8b1640c23bbc2830eed49a6055926886870e641a1526d8b163862935c3a31fbe07e2934c13103f91f0e12882d68f2303247fa478b8a561bc22a8c3110f161e443a487c30aa2134a933c52509a5499614182e105490e8e32685830e010c3e2c1902685270e8c149830ea4c719dc07e84ac89d7130c28a84eaa4c3152c269525f8fa6134a923c483248d497612c90968ca7196432985dca4b7022408d42ab87ee0aaa92cc28524af03f416a5255903a47f291ac6b72469494e1c38416a4a30bbc1b8922ca49f08dc17a8324a49b16242dc524981864922925c2370649492605c8020a48f03c40545245846e09d2921c7070b7949062fa84328f5f1e5436587ae8fb33ef437e47938f261f6291fc2ef247b1aec916523b881248e67d286fe8f471e8c24552378196046a91ac2ef245b0f4c91647978f2e1d7a917c3e5245d48ce33b82d6a4631d643ec522f8b1647a2519c525146548b6188878f102e1bf2915c3d90b0e190c37f522982960ca2913c237064d48961ee91f8a44711242ee52218d660ca290fc0c703f9487689b849ca43714dc81843458d6a1adc59a42c185820d124e1cf9b0d6a270a908c58b2421486640d87c50b51485e32d80cb057148562bf8feca4270c7c33452118e063862907c59d1f3147be20091eea41b146c2d7520b826e07d2904cf8f1fd9481e2a584cea40b0cb4901c3b90569480620b83b3056947fe2bf86b50df947f635a8f9aa3f71f4c26751f987f210728fbc58b228147d60b28346a3e70bbc3a44305860a0a9a8f8c3cf0afa02c409f81f8a3df03e47f051ed8726107a3d1c7a3103547ae40b87230de547a60638202a3cf0acc8f2c2890cbd3e0e1fb83811f05478e12882d4a3c3162c7f951df8b16080a20dc3f70712106a8eec04b08b2184403b9055087d476e02380729f27018c7c947cf8c22093226bc79d0f9e135a8ecd0612311475e3988000a3ab09140698154a3a701948b251d1805241848df51cf8c0e1794349862aa39b1fe431547778e921ddc15251cb860e08ba8e4c5e9061a01cc8e3c767046947162d08f90a1ab00e486a44e78fba139a8e1c03d085d47062348432a37f17948c451bd8bfa010c21a51bb87ee3f4a8dcc60508b600a42f287faa36f18fc14751b58bca18043449181231146ce01291b1808e) (ReplayFast.packedGroup 6 0x89c0108041202217ac31280fd0c1e336c14d91790831183e23581ed03d6089c0108041202217ac312868b08320a6c673869b0c6d1066494869b075a0ed41dd826904a20c9420c891f123a24841b68d42857b07b40f58227004201048088bbd17b62fa4626868b05362f0c1d683bb04d22f541928307157e1a6c5f840af992e07ac0f680af177a2f6c5e78cff17d20b14305868b20222f2c016829b05ce1e0c3c087630ffe0af481d40af8c1e02bc601804b192e07ac0f6901119fe1cfc60f889180ea419c860460f815e300c6088c971a7a07ac0f6845f182a404467f90d1215e1cfc60f8bf517f2069427f40af992e34f40f581ed004a02bc808860f19e632fc22f829b19ee43448578c5d18e601240d2823f23921cac6828763045e0c04334460f815e34f467f8025009622446b5845f1af2319c80c90af00e6365c64487290c1e0d048a54cff9a7a35d40024c679af243448578c67034a3222448c3bf03da15bc2b283b503d219ac16b8cff095913fe02584ff218102be64b8d3d0c2e00141df81eb075a07b4808846b056635d4057804b112102be0f681eb202217ac057889199e6340c65f868b05362b7434d8d0a815f009403a872d0f3e1ca47ca872b0ec607b40f5901103ce087c8608cdb053608bc448888f13fa00840208c670c6e04d433f8715015e12ec6b54d758d2a438a69ec1eb03da404413c4c7183d6079c01f831b03a2054261ecc031a0633bc69e8c3497af0eb41da8416927724ec5eb892105c225525ebc2df05c624a249dc91b12760b944974bc18c12415a415d03501691cfe014802517fd087601f929282bf001439f8c3d089e325c0f581ed0bea40440af8bbd17962f6c14d802d237e114c3b48bd70e7212945e08133090e10b20afc3ad077e07b40f58c3d20220acc39f844f192e07a4231846108b6358c6088ded1cf2351410e829b237e129486487650ed6045461f84f70e6220ac48580a1008e31fc0af91da8e7f07ac0f69011187a325c0f681e918e22ef45f48bcb0d120a6c8df87690f0a1cfc1738bc1057e33fe08d810c98e307ac0f6846308c2116c6b18c111bda35ac73c8d450d120a6c8df87690ed61e1439882e7058a33cc11391af004231fc020823f18c5310e058891a987b325c5e38c71187a305460886931ae930f60f681eb2022325c5e38c7121da30f46478cff188530f6313856f0aca15742b5911d23a246d40258047009235546778c3d18f64594887c35304fd310e8e891b5008e35e42528c42a1d702b438845d78bae199a67fd1bf23a246d43b5804700921cc400081a319fe32242528c2a9aeb43ac9718bff0bca00a488787310ff218ac300860308d2307c6ba84f52191443e00080750346012467f8bf8a1d707ac0f6901121d543b601292d4a1d72ffc606905b809a46e26c9c56f0aca129a6c5c059101134f6050905a99bf129408a4c71992e00141df81eb075a07b466f8bbd0bea40441598bcb236a2fa431d8bf10d2e198231cc02503d607a40008075034606dc0d6804b198e31c431c8cbe99bf325c00281eb03da1bbc37486e3202235d48878c231a7a337c8e891b50096011c6c98d0518a20d548b24d75984e338c8e891b5009a011c6cb8d5d094a31526b7c04b00e9356631d906a9a3f07ac0f3815299ff07ac0f484f70331306e22784328ff701340db80768fdf07ac0f690ea8e2715bc2b286130c2e129a002cc97000a32b211fc049034a01ca119c3ad03ce0eec4ff8ae1027e08cc55b8391064908ce38989fe8267028405a4005847e001401b8bc6800b00145fd4071809a1a3c2f0845b0c0a1fea002c005053e01bc038823f00460eb41df82b90ade157424e8133046612246b28d45008639e410e91bf0eca1dac39884a5022a30fc02387ef23b508ce2b7855d093a0a7c03783ad077e0ae4119499588c212946a641338ade157424e8005053e01bc11f83ad077e0ae4099823382362492099c04d09123594021868f237239e2002c29f00e208fc01183ad077e0ae42b781e70aba0eec119822d043a179c8c487650ed61cc44ca849d000a108c02691d900e611546b78041065a318c18689f7156e02bc0998710800b15bc2ae849d132a179c8c4876b0e621da439c8765043a184c14f806f00460eb41df82b9000a01cc3f78115094a306c34c8d608fdf008c0f3892511fa20ac24480af00821c440998c62800b001402380b509121fba60dc3ad053e0efc15c87d71ab208b41d683bb1a9201041968c61061a133455c49958bce46243b48739053e008c4ca80b5000a476422785ed053e01bc1d683bf057215bc2ae849d124a045425291391aea11546b049958bce008c24491a9089e11ac8ec804d1a891fbe61f84a51a8908ce03881eb03da404414f83ad077e0ae43f7856f0aba127473c869115ce1a64673407180e20afc11f8995183608cc01b8bbc99871d8c3c142338d0a0a7c17387830ec608cc626c043006e2f2a60dc03717d126561df83b500e20b5c15f823f00464b8c60d89950bce40ec3b4878505ce1a143488d6a932b008c60d8bff19b61a1417387830f0e1cdc398804118b61c740398005016a1fbe2448e788e3b07ac0f481a3036206946638c710c730d4c0cb4071a5c6323c6268bc719864b8c658863918361a142f382330ed21ff432784890f0a1dac17382c51926087460d823f0046))) (q (q (ReplayFast.packedGroup 6 0x2fe46018c2708b6139261bcc3717f700945fd4c37800a2f3c5f98065195a1a5c6b08c47186e437c67d4c478c0a116c82b47e38c221f8a61fc63b0d2e19f261acc3508b630de22a8d64986b35342308d44986730cc8728cda97e745645e7c00500de01b413c8005001a30dc5e7844f248232b25e7c06700d601b40228bf3182e32146238cfb177a2f3a5f9c04500da01ac03380e70ade15945f984ac81cf30fc63f8c1119e6313401280a10586039a5f9c019195a18ec2fb861d0bba019c035806d008a1a4c62c8c3518562fcc303802500ea1ca43988f950ff242dc3158c550bc61a9c6284c5980da31343948f952202324a626d1b317f530de1da800500ce0efc03682d500d600646568ce9186e346c6028c751a26181c0128461232a46cc69187290e6218ec30e8f950ff242dc69590bd1a4e178c315867f0cf930f680086fe97ff33cc1618c3e97e330f467441738b721c12004c00902e52fa62fa842c97c3043c0024bdb801a00c400240af83d607b40574bd580b645625e7c02523660284073c0e70e512f2e1df83ad03ce07b406b80db00760ad25e1c1eb03da089c0368020935311ac89c4711a0c240ea2e3c1e703da00f406a4249835600020b3c04102b1039e10f873b1f2a093412480e70b8e059c388499588aa26524bac5e10c55246e2c383d90dfd225e7c6840a8a3f147c0b18c8090bb114c8554803a37e1fbe66182e68e83440c402471d88aa466a389c2c50eda43021ddcfb102810af622c8802815f173c0104005815e00141138974826746fc2f29180800b02bc64b83bf075a0ed497182b30e82001416b81330e3a2fea099c91b25a500160998005192e02bc65092e3075a0efc15982bd07761c4a3a0c133057a0eb41df92e3056632840578c97000a1fbc1dd8741192d1fbe389874199260b1465847138ade15942ae856b094a303488e8d4d05361a4c6b089750d2e225a099c3ad077e4b8c15980af192e00141da82d50e261d045f2885d135200b414d8bbd237e1da439c85f5006e25d441480990862121c09980370fde427434b8c58977b311c1618cfa935332fc1618c3290bb15bc2b2869521c612a23a0cc970e260ed41df82d5057a0eb497182b3000a15bc0f385651352222442e829b015a332c65f8c3300a212b407587410ee635d465f910119a526a64ba80ae9237022c48d497583d607b44ba4713815e07ac0f6871312eb00dc0104713876a0efc16a8c9718062fcc161811710590af61d683bf25c60acc65080af192e001415e81eb03da00dc010871312ea323c14d8099105125d6447871d8536323a389c44f24810eee00280af0bd61c4c34a9064857b10dc2b7856518062ffc15e8c1708f2183c25342bd88a608ce8a791ce82bf10dc6c940af84662f6c0578d45009a1c7464b8c1102be0eec2b78565094e25d486f8cf304ca0af473c4975815e325c0af83bb000a113c307471d83d607b4808873e846708cc2438c9702be02bc1dd80050ade0efc0f583ad0aca07b480882b30e3908ce0f581ed046625d48088bca931b03f408a498b872209d24bac0af0ade159425383ad077e08b41598c97000a057c05783bb0cc717ac31d86950cc1183e2f586628467001464b815f015e0eec2f58233089e11543078d550cc71a5481b460f8ade159484c4233992e057c05783bb046630340f581ed0c1e40445ff460f809a00142f58c97077e0eb41168029056601d4394872d207e1e7c31c8c1f0d2a198c4ba8f43180508ce3078c9713160eb41df822d056602bc4d48d51008208cc4c68c6093530eb41df822d056607ac0f689a90042046c41449a9875a0efc11682b3192e009405781e7008210ac4fe8ad9131a318409c813f00021d9c117498d804a013415e498b992e057c05783bb000a15bc1df83ad0aca15742b592e30566447402680250bd6466c03a8cdb0e521a54331903f131518e634584ba8c1f183c394903f192e0a6c148800502be02bc1dd85eb0c72466c9718cdb0d2a198c4c5c9751e8632fa4bac61303d607b41138021085618da38ec663094d18e614d81eb03da4044665460f992e0a6c0af80af07761064026804b19de09946654419804a01d21ddcc1717c235946a6804d08aa00940f581ed2022334c15ed07123b102be0af8ca9000a35d400281ed03d602bc1138021192e15bc1df83ad03ce15941dd901108d6010415984ad057a10643078269064a262c25781db1352263414d8e79199e18e466d8c5b0e5a1a2c38e879f12ea02c425d498b875a0eec1928f030aca15ac283898b1ffe061c4d4898d0536333c66386e719c526360f389fd156a263409b8c65036e317a4d4c3ad07760c945ff8bf5181206c418389a88c1f11ac13486250c1e40344c5c0fd12c1106664b8005015e0eb41df81ed03d6404415982bd08d63c0c26d822700420104011841918222fd422f8c15203242bc6138bf9009204740d2823f0e521d1c0b98269067a302220cc5650ade11ac2568f0303da07ac11380210082404401183ad0776106473c8c6305362f0c6b181b3177a09a41928d31060e24744c580fd030e3ffa5e1d0af177b31fc11f872b0ec6472c1348d30883311ac78181ed03d6089c010804120220eb41dd845f08323ffc13483250c1e333c6328d33053606c4183898b0fff061c0ed460f876a0eec80c90af06c5106623581ed03d6) (ReplayFast.packedGroup 6 0x1b5a15dc2bb0659347e12182b69a37006c0ce4d178ec608c2689c6ab0bb9343e3238ee2851f029c1474d0b99763eb2189c3130789340e128809b04f933fe3d6840a99f7165c1074cf787de083a679c161041133be1ff83c499d305740ec4ce782de338e2cb820c99b70f8411b920499a7191c93842bb87720aea667c66f0ce61772665c3e30401331e04d8cc3846e09fa65fc59f095932761f082430ceb0a1415a46718ce219d42ee4c9380724752644c02f239125d63038974990b0f3496247fb88b21fea640c57524cd0a4e1e7829298ff114c88a4c7b8c0a463260fc04b20d11996007866497e317e460f49a98b262fc211ac5e904690b762f789a88107020c16e4c7581ea4a7a639c597259d08fe013823e98e30f8c9144c6d87a2482a633c3e1244d079601791ca8243079409042f184460bc261bc3d5186d31962cd90f28b6f166c2db4b7187b22dc2631c589223131861f291e898bf01048e04c5d80d646ba62dc3fb1fc1316679a86dd0dca1b8c79947c983ce1f2231cc5f70c7118262fc860898ab11e48a4406d80da3c0a626c043213d311e1fd92b0987f15dc25b85ac986f16149664c358b0a102c7df92cc986715ec1e885310b563fe49604c2fa00e439c1594c2b87b2161c3a88f8f03ea48847cd4c278afe04e41ec81f49847094484b4c1f885a16349554c17818e49d260ac2550cea3fa2608c3e103ce031c7d6855b040930360b08f7e9813164c2bd85aa8327064c89e45b78b1216da0adc15b041930161d98c03874e0ad21ddc0a100560eea5ffc59702c608325fdc0e1041d2fe638185ba97eb168c5f9c0fb1f212fc62888fb497cb0ff48f14be182fe0ffc1af4bdb87720ea411b82b497ab0f849018326977b0f348ff4b718b0e07da3bac7750959257602092409227163410147278e4e083a3e7c52516e11dd68468067094d18e601d82af0489125e24984970ae1097e12f87de80f700e40fd807b21a9183e02590ce8c13010421a456b8bde46922b2c05d024607040ce451f89ea1b52272c5f321b908d61868234876b417412640e780c60682043c0e7010e2f1a0afc39304e9021e043815f00b62f820afccad02be0ed40309158876b113c3e7415f810e2f6c0f581ed00fe02640108c97185e0ed411392c3113e0b0c649408797b632b40438005093641da043c0870c120efc2b283b50ad6057c002806100be016c02e82d50a0a139428f86391a36343c63a8d170c1e13844ae46398c12057c00283b500be0efc02d82d50a3e139403085650ad6017428281e9177a183c31c8083122518e663982c31855183e31c845308ba352228fc0610aca15ac02e850503d224c449b890d0106147c47744e582be0014656860f00c21392304c6090eea0184238815f00092f3e065865e978705846364907813a074c13b477581ce2f1c3ba8cad17aa1f3e87380048eeb11dc304473f80b21dd231ccbff1a2518260738bc689cb15bc2b2805b0961111632d80d681cf32b427280e7089e183c6c984e5195a15bc2b28609000a019c22284ac82bf439c65640e781ce057c64e40e781ce13948748cac888b185c2f58695088a18da073c0e7192e057c0028045195a1394606802500ea1ca47ca915900ca33bc86087cf1aa9039e4838c9702be00140738639195a13942f5918e81cf01146a28bc300d6019c0734639890e001464b8907195a139403783bf076a1cfc31c8bc300ce0b5408a89311aea2f9231cc005008a057c64b84e5195a3034307802500ea1cb43cf86388e7f121c002804502be325c2728cad08d6303401280750e5a1e7c31c8613179e358231cc6391aa9057e48384e503d6079c0af8025004e182439f8bf521a209bc60a8c0902b20c8c3768c228c1332b427289070bd642220afc15f0c1232b427285eb0c761a544cac49b0cbd182621b8cad09ca001430487cf8c761a5430989948c13013403a8729207e3e5464b84e517e61f3c82b85c10c12307c8ec826518651f3e21b8bf117ca1f3a5f9c04d00ea1ca47ca800500ca32c48608c92932b15bc2b289950cf92f3e2b78565187e265608484a88eeb18443ba4907801a00f400248f18d2a19f2448c89111e204e44804891827e04ec475483d844a00ec01047b58bea00f484444e589ca00f48458cac8d871a4c82d44e5800a2f3c5f980650f6a30d42728c0319de466c68144e5800a2fcc03287b5179e30d441e8063008a181c4488025004e30146068bf909ca307c5fa8d8b20d2178c60486c3184522463038005008a01d43948f95219e224416290571a1d224630390571aa920f600280451a36305c67d8d85004a22423dac00517e601945e789950f6a353460b8cfb004a437a3dacbcf17e626540028045001a1ed43b9873100ea000401280270346347c5fa47b5979e2fcc61b8995195a18ec0028045107a181482b843d004a1ed42fa8c0518221e7c3499161097520f65e78bf3186e265441e8cad000a018c0328cef18f642dc6ae861b187e358241ec00500c6019402282bf01ea20f46a68cef17f6433a41ec005008a108c41e8c1719f600943089192907b0014022806f03ce309c5fd90cf19d2300c63991d10d26009465f883d120e257c03a827d08f61ca43968c710f0a3174173811d21d52fee00280450ee61cc45fd8074984f3044679802525c2433a4cac9951aca116c6a244e5982e)) (q (ReplayFast.packedGroup 6 0x94492b4349878a0d2416a4a778cd24c8c795480b901629da9aac37703794d4e2fd86bea6471adc991498580ee1d9c81d40e7a696039a405c80b13094d46066934f829207f29a6c1c70fbd4d2e00d80170219344e6898570a69309dc13a809b0c6d08f61c8823d011e09d21a3c3f3068d4d1e2f986c4a67f16340a4933e85a305e41685345879a0db490a8fa510254d0e90a8bb29ac30f946b0534187f645c298bc137262d3fc61778ff09ad719246b54311878e0c4299fc0cf03fd4cf61e686fea367041c8d98020a677131c09783bd0ae141163109044a6731adc3348ee8a66f130c267533587e62db2999c283079e1c6a6b5c6b70df52e9e7f5863b26152bde57b86471ad52bde5d38af69a7b0de469e8c6ca66308e40684be184a20e2c5f052f587a24bd2997c12b0ae10b061608748a65b04fc711532b856618ec2fb865e9fe30f447f892eaa653007400c810ca64f1b2c28a86f0a64b190c15b51f387e247ca991c6b5168d034606882b2a6433f743d3531f86da4b9a181d31f06062cba98fc37b06e22d62893c555224d4c7612883fd1fd1132626486b0a637161c98852538dea0bf41e2522d8d7615fc09d922c82eb1c14912417187ee494a003c175000e05c298cc44108f54c5e09d8a42a62b0f4c6695313a5d63f7c90a531186f24704636530f8472023c13f530d844a089c13b4ff1827e3fc2985c5c90cf93f561fd8fd4a6130be41b1530787f64c161ee841ca5c3161c970530387d62db2980c2970e91203e22c8611101d4bfe31a86a2a5fb165c5db52fb827e1ae418852f98c2e1772181c37516490a8e18182a2a5ef2f941dc8c22a58719dc9514753a5861d4a97acfd90f4e4bce1bd840a85a30be461140a785a2029a38fc135027a1c7a978c25905a94bbe3ac881d1fd94bb62f882b6a5c34b847e352eb87a2160409f81f4a47b161c09f923ca5d31e9c973c3eb08153f761ec85870ea23e3c7ee4ce787e6339a7eecb711fba1bfa3cbc75103e90d1e0b78597068e1e5c10652e58bda1afa7f8cff106214b8640d841118d945962c383d922ca2dc206bc01d0026035a96ec03b00720c928a4cb6d21171b2c5db40d9a116452406c52db8c6a09fa845c015001a03627a3c6d51e8d2e3e11e908a938b2714299852b171d27164e9852913894b5e3848eb4a5ab0f6c837505f8cee43ca5d3c64d174d2a86220859f20bd202e0b2816115410a9632482a48f331e6440552d18bee198233dc6790cf61772104c71b041146de0c781890041348e37a8d229a8b15642418d44814f029c8db4bad8a562eb2967c6350d4147d636591f4a59b131c2b8509987c6053c84c52c5879210323afc75f25871d340dc45c787c6079c2c6916f0f9219942e38ccaa5331acc0989298a44712b4255848124454aae40891fea5270c942fd83288e031b2428642a587ae0a94851870099df0bcc6775279852e1c6a938c3d723fd499e13b827f00be4032799cf33054949762fb8feaa0d341a415152558c324032834c13120d1426e01e909aa453168410d52279f4a1032910cfa51f35482e1fd8f90a29f04e48a752038b4643ca8f4c5a31f31478e31186d28e2f1c5c03b51d987f63f4a8b2c75922c947561fa8aa4a39705740dc51c98fa2134a8e0cfbf081546e636584c302b7165c0ad51a98b0246a28d9c17d220d46be2c083cb235304e40fa519b8306497218bc3b9062e0ad25eac3e104822f528c9c61f0cf9463e2b080bd01513ea61ec8fa8a31b11f48b051818e0a107a8bcc2f306bd459640e8700a2c7168c7424445888a0aca742c7df00c63e42702c3e1029e03340fe42c99d0a38141648ea0a2c311048adc59f094d456630a86d2a29f0f647d4875924a90c5618a83c4a29704c40ed509f8b461f7c84f8f9097ab00c4159424384862f528a4c011033944f61fd8f84a23b017c8b15009850a40227d5c4011f55327632c8c9ca013100480451158b06122437f510b81a635e282fd05f0a0943b61f58373081543ae3848ea6a1d30f3437e50dd8e1232f2804c677201143563868eb4a19f08dc15b50ab8c963b1284fc177020d427611b86418cb60ada146c28d0c81426611e8324a1170534192508980b6018c0eb50778e1e3a9a838c4410955042e2d18677021508263ae8208a0d308b4195410b821643ca6b1c22b1ac5419612d8fe8a0c33f7c5b8505d8ae63e8a336c17d0cd935361e68d4d081935860698d6086a3362c7d44107820e0d4281bc5870dfd40d67c786fea0570424885501983d60bd47d54f358b0e0f6479a81f4a00314e40ee40ff820a03fa7dac241029a0caa7d8c22d06493cd67ef8f9a9e671dec3aa4f17a11a003478b4f038d7a0c9a6f6c6bd0651365e0a3814f0041364e35e832a998f18d46634d8b9f7e10326c2c3ef06fe225c5ff4d038c6a340a533c3ed07de299a6bcc58d223126164ec816f130935d61dc83ab064d03fe07f802096d305140104a77936a2da40b18a769ad719245724d658b06161c51d4641890219026b1c2f500411e2e35a878a9ac316341024d5d8d660cb22e3c147004115be2ae856f0b8e12726a2c2011a8a080a6aacfcf22b60f126a8c3ef07d629da695c3ed1a5535363d38d499f1e2ef26a2c03901b1350e101820100723c5a69ecfbf081d34ce11b82789a6340ac8468fba9a570fac5824d2385ee0f1236bc5cd0b92) (ReplayFast.packedGroup 6 0x174e2d285d30e113a6e8e081f6926f051449b45d3851e0f6c1c7811b0232028c07b85d303be3bbc5b445d387b60a3c08d838f082e0ec408c80f701463e0c93985a51d3611f477785d3201a3d542cf8539094e2da49ba4f558a7a4eac23a869c9d370e3c2d28e9b1eaa42fa74dc3db051e046c1c7841707624b7408c80f701463a6c06e45d39dde174c5b48dec9d373bbc0518b692495240e2ca859315450a3e2d287092066240c74d9167051e169493c90bb222e14fa93cc50f24f20e042bc892ca4f316941f184172176447c66591bd0c124eb2819c9031d36143c8b385a50e123e0c9c9892da76e24642d587e91f1623ec814894e920716943848903206619dc34c828f071e3e8c7c193b3223d240e81986730cee1a6414785a5120624b42cf86c70e12112c1c78f83201a09f2496c5a50e1240cc33b86971d36143c8b383db071e3e0c9db9389121207842bd83d9123216ac3f487eb1f161d449568c2b125a2dc449582ed07ea49e29dbc5951231240e2d2870920661a6474d9167071e143c6618902a71315e448483d90dfe206c3e28c0912dd2ffe1f78bfea12b01a484a52ad8ea22dc405583e105720ee46154f8998562dc41dc8f889207240c48c93890b2a4ab2819d0331d360a3c2d290bb095540ce2d293b72065410e1f79042a06716948198708a71324ac4848c3712cd40ce819827d051e0f6c20b93a3095540ce74d828f0b4a4e24857846f27864f040ea814d028a14f49c39032a78716949db93c19d360a3c9c4846f277f16942a15033997e112c819440388060f129dec5630ada12b29dbc38f0e114e2634c84aaa6e3167c2824e9ba76e3a6c0ef8145029a07748b3828f277a4dc433b939107b60aac77793b32712167c0c2903309514e260ee938900d209f29dec28f0d3212ac30b93b71d3607740358635089a167c8798930a77701ac22653b9802a003406a475b8eb616b27a4c6250bb919462fa91bd086a3d2432853b7a76e33bc9db93710d323b046d68ecf08c225829dbd3710cee1a6474d847b27223e0c9d9cfff04f94dc69b893b2a76b14c429689c8a6e30a3c9b884aaa7670a3c2558e9b0cfe4e4420283db082e4e8c74542bb857610ba9d8c5c908994ebe1ea81f49a8b351425453ad87620e9c19351678b460a3c2d28f9107f61c227eac2251fa90a3e74d828f0d324e4489ecf831f6b474c13e4d318ac615b42534cef8a5a14c447949038af615dc4814c3583d233ba2e8c3d518690a3e2e8828f27223ed489e8d310212459c00791309f6b3ed4698828f001a10ba9d5c69b04f934c62e893911a620e347eb53a99b2e0802698cd310ba13ed689e9390862f0f841208fb5062e0c929c0c3cb03ed3f5611482b48ba30a3c2d285d10e120f6c7ea9281001e4e04920869ca74f190c0434937898e24da9d2cc370eb2207418753a18c4a4b1a8bcc18722f142fe1c78fa302964dd48404dfd853a0a6c6fe4931a00e10b480f85f90655174674d828f0b4a174438483db1f063e141d883fb07f2003c9a5893102a64e046f6827d0ba601948064931801e3fd4846913100ca09f22e8c5a50e123e0c7c283f912620194806862d0ba124c62d2854312b624c27a4c5f3217e199a768c9610966259a74dc5a5273d3a2e74d8dad1da23a2c02582e9858a182c174428f8b4a18d4147823727411946020832a851f18d42d2828f210211ec287939107b60e3413f91bd08fa129c8b085910a7e3e8c2bc8fd3076224242d58c2b0fd5110e09c81b8859f24ac49e82df12ad0a3e31a869d0c86021c221939107b60e349c3827d1e92194496393a31a460b3c14753a387ee0fe47ff4f49871a3d229d0c27f273f0e3438442bb80860aea9cec51b0a4a2a6a18bc3e1062d4e6e28d8525175d4e668a78ba0a72f4aa44ab539587c6053c01e81fca72715ec2ba89048baf17342eb53918b4a1c226b1c3e31ac60ca419382251b2d4e3e0ae9360a70f08949c34829905a0b7c414538da5ba03729c5ca5b0c9a2a4a953c0c50041460e2e785d90ccd24de17a918284171654953820a925b24b46738936801f003c006810ca713077c0ee8145034128ce2968a3296d300e45b45387844e09d27aac6351e9346f413f4dcb9e923d5422d8dcaa40b0f84902538586d6102a18cc53106311d6e3ad820ca6c31654953820c8633146c9b0431386320c4a9c1c5930b550aee1f0803d00820aea485c90b12214e063198432a6ff146c2928b7ca6fb18d434e537b889a174c2655379830214e4282493380c601948bc49319d363b047688e8b058a24c42598932a6ef15e4874537583be075427b853c9d1f0b1c1618e8ea6e73e94207537192d211044adc5250a5a256a913c5d30b921af2777c22504563bba885c65b22152606298852513013c0e1e6922721d1262e11b898a922703244894eef8bb6173c781490d977a0f347e0490b92160b7c4864df79bee0a84777536f8b2a0fbc393536d8a4a24524ddc53113754dae44b820ea6d30fd466b536786ea294a3e7c52d0f9d4d962928926937714944dd53638182046a954c59507de4aa2353c3290d4e37b29b0c52513a14d7e3e285ae9bdb4a4c6f64aa987ae2aa268dc0151a354d7607d92b29f7f30dc7df92c4a6b7025408c535987fe2fd29abc3ef15494c961fa8bfea06f0f643a88f8f16e240dc055932497e7168c1fd8bf2a4af)))) (q (q (q (ReplayFast.packedGroup 6 0x158c2ad8d471ae24114829424f809630ec127846108b61ec668a9101218235b46a384a51881186e2f18d70863b1bd463c424f9932012c61d86071602430430d8d6d0d26093c18e831b1b2a31a42f180270c7318ac8818d6e849f012c8609101189e17f4303824f06621bdc2b683c30ac6156c11287f91b3241146ab8c6b0832000461086391b1a25d43fa903f20da059464580630f6131ae394903f21de41b23fcc04b21821bd436e8c828f63012c31c80a31b1a40444ba81230ff231a4398802700e9186e61d91011a6e181c025824f16021bd430d8ced0f6210646358c8d18fa1b746788d2f0c724d4c6124d2f8dea4d4c6c84cf18bfa1bdc18e82371b22309424d8666991b30ec580804b212233b2635c04b08320cc462b8d7318521a4c03a8001004e068c635831b0c723b844ba87f5207e41b426d8165191a018c8094ced9a6e186c30e86f51abe1b7463c8d5a99074d4c6ca4c7d8d1e25d263cc31d26a530ee580826f19551c4e342871296032c04317ccab1a6e18bc8d64c2d8dee1bd497c4b0180b2189c13e48158bfa1bd435e47f188d246b236dc6dd244e34fa2ffc2c5160d17ee1d783b70a03105c383443f8dea4562125c5fd0a15016602c8079889e46b202cc27100b2092c03c8d4e8497016413885fb04c6453467e407984e2098c13680591602347202cc5fb207e3e541368263076e0ef46c4807906be10fc30391010a02016402a9185218230ec69d8d352212129469740598dea158c2b48c79185a092c6468d7f18fa141402c86db2182186c645424b99060cec865824a8a034404303850118f230b42ff8c8d0676434c125c24b18fa0b142528c8a8bff42d47a18c7c8a03181c8c290b71a8242d47a18d2e887f098c64a407980f217fc69b407984c609b42fd8d891f2a1bd43f888152202093c1988079087e188428086da887f40fc7ca90c1049e0cc467686f5087e1b6c30d8f431aad10fe26d84f9087e1bbc6a54ced8dea34ec30d86db09b6140421f8d2e80f317ec7ca90c104da01e461d8d3b094a453469740798bf63e54860903f00f2315c6cc84a51e86357a40ac7f104c617ec81f8815087a33c240ac26304da33b46bf93e28fe31fc440a8d7f8c4234da40ac2631afd1fc6131826d0fe220549f180590dca357a6bfcc9f00b2325240acd2f00b233b23f8c26304da43d49f083b7077a0d8440a87f1102a35fc81e8d409aff205419d86ef1afd4f8687a826304da17ec6c48f95192a440462b833b187543d6131826d0bf636247ca90f527ca440462b86e5187543d613185fb1f2a43d41258c94a1eb098c13685fb1b1243d468482c5094a366287ac3bd076e098c1368361102a40f637286e31a6936267ca8d8919d5205623884f703922052686cd0d0dca34b26c4cd0d21ea31dc3728d2d0dde346485a84f91a2240f436a45fb84da09c46c48d1d1a1a1bac69485fb0dca3fec69653df8d0e344430e8d249b131fd4136826304e24f7c6554d378dee1bd411285fd0bb92c0667e8d370dee0f042b686f50786158c1db855b077a08942fe846d208a17746c483610c3a0cec16b8d87058a2c029efc6f70ada0f0c2b1855b044a4f7c2fe904527c14f7e9ef86f70dea08942fe85dd0c364f829f2cced27c71b9468453e1a7c21bbc3718d40a7c34f8469a8d4121721b7469f53e18dd64f843728d7ea7c342e43728d9aa7bf4f7c69786eb0dde356c85c8d4aa7bf4f7c69d86eb1b2a42e43778d7aa7bf1814344862b0bc645a46768d070dde42e467c43b580b20ed29eec29d20754f6e02882c3076937be14e8dee84bf0d4c12f53d9896e191c61e49658c9219344b253d787be07f29eac6130c3e09e21dac60707694f4e09c875323514f462c48e1887370fb4171840d07360b329e7c3ef0b2a40929e6c37525cd4f1e09c8fa91ff24f1a9e5c59d07f61f7a4c2c29d130940f619890d280e740f403953c9805201d2836c61120d9362e6c58f80a78f144460453c595de19345cf495f92be12cc4b24959897225629e1c5310b5d4f060b083f326c14eee2c58204a7670b9496253ab900e43a29d1c3dd05554e861e682e50c9248e49625375881640842d7440986da1022979c3c725e54b062c9851b0b55497e90a86bb24bd340e1c58d0290bb014c42e47fb80521fea332c1e70cc90b461c582d09acb15e46b24235805e08d233cc3d12581132617e84c8851b19e4146529d877e021c32183ad0571494e2cf929c8b87018c2e14c3d8af230f251cca390a2228da74dc3cb1d350a3e9c8838d051d40ce0f592528ba703ec08c428f8b4a1c2414785d3206603f407b93750c5a49147c1900ca713453c54f53759986174a121c5ed0485174e2e9869904fa40cc2d287091f06474a956c4f72775445e88b80dc8ca30fb41f58b068ba74e441ed85d30d36194420b93a304f942fe11393a08ca3174c34d828f0ca211ec873811a8ba71a7431a85d29d1714c44ee45d3a17e0f6c20286510ba619fc20b93a3276a3a2a85fc69d210242fc88c803d0c6a44c293cc32723560c9285fc28f210240cc07880f707b642fc20b83b125ba4e3466581471dde00828b3c3d70df9445e00d81528ca3445c2e985a50a8614fc8b0847d0ca1445e34e85d30b4a18d42a150bf82360a3a2e9c5d30d321694819839104fa474c8dd8708a06b0e9c1b1503382320a3a7aac3cd2069) (ReplayFast.packedGroup 6 0x138c73c8bdd005210fc3f044e3897a1b7c31c8bc90d26118456e892321ae1a7225ec4e30dbe016466a8d671b062f8c34885e7005240ec3b487850f3e0bac20291c3090e4e4425e44e38dbe18e42b6855b093a0da42718d671b063064348848915ce249466f869c89c71b7c1b4855b0ada127431c80590f62138c5f38bbf0912205444985f90c5e09e2271c69308c2138a40ac69306d20164271846110290da602c888f06d23362447c29d05363072271c4e319be248a3d8c43700b239e45ee8c13237e10fe3b28f950f6233d4113862f0bf210fa3d8c04b0f611b7e31c80590dee1bd42fa86610cce42fc13c463980b20f041d782b321ce446a21fcd710dba10fa305c06112e917fe02c8c90895f02749a6908c887f35cc1aa8cf482e709a40b94369853e30020b9ccbd0dee0f041db93ff02e6185c252869905aa19f20b9c36900b20f041d78563076e156c139817305ae0ad421f84af17d635ec6b68d8d27fa117c348888f28022b72257c0590bfe12bc6688cf917be18e46bb45ff80b239e467a8d69053a0b1434285fe895f016434584af17a22f345f382c5053a17fe5578889280112be02c845f095e340466c8569858a182c0259191279112be25785ef185912be02c888f113e0a741628cc0887f09cc02c8d1919d634546628d2517a6182c22f8029232a30e40338ead087e12bc69686df1a5223242f68c2c887f01646628029009634642b185690a0e31dc21f81ad06624a6c03b436987820edc18e82d719320ef41db90af06d23254a0185ff1971500e8578c6e8bff32cc1a085fea80318cc6164639853a18e29ffccbd0ada158c25391398bde44e29fec05919ba0a746c641738d3605ca9fdc2c5155d4fe62e486d0a5e319a41a28cb49f73049c7dc83a7040125764ae849ca5bb0a145f283fd078a308c04380630c864b8c15a501987fa0a141798fad203207b494e92dd004224cc978526b87b202c493553f787720eac19248038536200a953c0bb254d40be060902ea15b004485653f587964f323e0c7d30f8126a636489a8a16f15e485b5155a2aa1faa9f9c0f9080240129f8c3c706f2102a9f7c3c925bd4fb61e690a4a7d716846a053e98ab6158c2dd42c981c20b229efc3f727bd4f9e1fc8fe89d1f0f7494042c99d1e0b229f2c0c705651d6e0b0875aa7c70f740b853e18ea21fac9e146f386fa1bca9efc381232d4f7635a9166a76714c42d5537987be0aaa78cc2a105363c62985c09702354be602c8e79053a345288dc3c1223535fe6bf865ea51315fc261813b24bd492e07c8192a4130e247eb51c5822e038466b501387b6404a6cdcd9b0cf1350607c8d40a30b02ac08b517d87de4eca8afc39321dd45660558114a237016415a5103812e046287dc3d5053e07da87ac05907820ebc15a50ef87be105a865c3cd19a542de1e690229f1b2ffc7c692dea16b058c72450518af60f2c9e7495f87ca41424acc95f096e2562854d0210815424629f8ed6a0c348243f55053a6be206a828c0c71f993ede2c086b91f6d413e975923109a50b0617782c0a08f3e9496f5045871a107a81ec58d01920812809c38122bd3bb61ed8eec9fbf16349444fdb8d6a1f621a3c2ef06e21b2c1a34fbd871e107a3ecc3cd0fb13d261e98fbd24293d0e2d093789e27025c0ef4bdb97b6319a776c2f307020ca26ffc3cd21d937ce61b8d9b9ff216ba6cac7eb1f1e48526c4c15d1efd35fe39286609afb016466c8d831b1a30748da8d209abf0fec8e24d5b9e263bb41508df29aaf15541004d4b853637fa3adc59507e61d6a6a0c4011f2134fe2cd85709907320c7d44d3785e60f849254d35870a45e238dc22104461c6a697c2e320291e8e2c387a31235341e1ed8cf185e60e046154ced87b61072646c3d919171d447c7911516e1320e7ef891a98fb1acc0988f3498f3190c0558c6ba0c2246a4c2c5e713090d3e1a7911a8e230134014871098d317943154c4f87be47e2614c3d70c9215e437f44e38d3a0adc56e44e198523b3c76084531d71137e26f8e3f09c63af226fc4e109be391a61dc5e727b930a66148ec308ae3ada614c45d08a23aea5f7c5e518f52fb631d930b0cbd2f6623a91ac978b0f647e0891a96031694382471398521b94605463980961c4a303c6070d2618e24bac56d0ac6413a40acbed0dba1ba45f7831d17bd183e162860e80a7014c88647f9809a009c0d8807686ab1bd431183550da51b6e8288bdd08b6351a258c5630ada12c2317c6f70dea3d2202cc0590c5d186e87d807680b3016469b86230c361bac37288151b351a1e34986871a49186e02c8d370c46098436d8d408a3f13e437a86230da10c7637a861a849f1b746834059992a1fe43fa8f9500b22c041278bd318760c745f686dd0dd22fbc5ef851f06620d5c8548bc48a3f1bd428f8fdb17b245f45f547f980b22c041278bd31876181c37b856d0786158c2ad82250bfa1fe418e8bed0bc61b743158bef208a41445ee47f98d262f7230dc62109ea1b42127cc3b049e186c22d804b208d186e1278f950fea30ec3038b010dea186c63c8d370bfa1bdc2b683c30ac6156c11287f90bc6356c6be90450dc6366a30dc24f1f2a1fd43b987311876181c5808225063a17f469b87f9009617842f1861b1ab63644230841908d2439c61247f98ff21184315869327bd1fe637b856d0786)) (q (ReplayFast.packedGroup 6 0x22a635b88a898a71adc4174c4b83962b5a426c84d027e211a222c3dd002608a4112801d088a3f52434c13710d131262c4921c983b3a0c75a8307183931162ec85cf0e4a0f9432f8fd490b7192442d4c41812a4e1a61cd03725d112c63a88f8f096130c61f78884984348547d293f0983b0c2479a4c19827204ec42f46e58b2e058c3724c1387a24c42607c64911512fde35b8bf698171adc4454c079116212c09b885a9807089c114930d0d2a0b5a428c64910a130066008e7d05363a7a600c2a1053e39d25fec3a706bd2fde35a88a692cb023c11c82749253094480b492592ca2494323892885b70b6c6ac82d497d7167c22086c68ea71d4c7d44be382de0dc436583f31f3d2f7e28a91b8912f225c1064bd185e60e141944bcd8afe1e225e4c48d0a9e13425dfc3ed05be3efa5a0c1630a3a4d8256bc0fb220d2abe20080f90425295e32687b092eb0b7c40945ed8bda3fea491c52509c5227e1fc8f849127150c76b488f8a3a16aa444c3df0b16477c402820090bb164c2714815898e062c283480f8a3a3022402d3cb0c4a316a3d8c3cd247210323c0c44126e11db609887511f511d7e1e692de8e3b03f49ad47139f163dfa388c3c726351b961f786dd8ebe083236dc37f079a3e32343c09503bd18e61e5837f0c5f47048d4433d8b0204fc827433b8c2a1ab42ee4339867a0ce478040919cb20cec7264085812202140104625814600e47c945ff9f2217ee1d382028bbf0a146018fe880ef069403b451fa202419c8ed45018c7618742ee44e38aea16aa1ddcfa907762dc2258cb71123602ac3218c62895f0f348ff83c39f4a37fa18ec3bd075e016418e43698b1216ea038c17903064a9a02fc4550001000e00184af00be0164313827680bf18bc31285fb197a000c25784e30bbe189c1e183b700be14040e4809506d201c410b84b08a0318942fd8cbd000612bc27185df0a020da402c8c9f192232cc6518c6f0bca015c63f4369876e158c02f85fb197a000c25784e30bbe15b41e184a906d2043c10b436980b20f041d78cbd0dee17ec8c98697056a1bd48358625000612bc27185df0ab644641b48ad70bfe18e45fe45018bbe016437b83c10ada1bd41d785630ab6147c280906b23261a5c15a84a90dba44641b48ad70bfe1c4c31cc0590c7239e46a38d69237e181480788048c7301641d783bd091217e469c8cd9064e36441848ab48bff348468a8489180d140628f85df1a1a1a1c28086db0d1218e43fb85ff0ec61b741d7855b236a302c8168bf70066080c06f46dd8062462a36dcd990dca34ea343c5011a1a32cc34486390d0e327a31cc05918d218e2343c7f5207e4394618407180e2326231cccc90dca3392312ccbd000612bc31284e28bf717ec317c4af0c4e000c02c827e8bf732f400184e3095e17ec33f85df00b20ebc1db83bd00be189420b87090c5e43e419292f08c5f169415f80591932327c6488ca3100621745fe810f186118962ef8c9f08a6328a305c4c30c0715fc92f45df8bbe189c113862f0bea1a742fd45df877a01b427a83b70c4a4ab41b18fff0cee17ea280c6030c02366203bc029009201da271c4af0006329c3778c9a89c3138455b8647157d13863268649168112f60db880e895f32ac2578cbd00060ebc1db84bd0c66140225ec0590dee1bd49c385dd0c3209d2257d13319550d562f5835486d301641b48cc5180e0a84690443f87ae295a1dad14f17250d5634d8660863b0c9435f424f80964f22011c38d0cd1000e64c8023006e49040014173a37e403c8e7407180b232446598cab236a2ff2001c02304ce01c40b985ff0c720f041db8003057e0b5c16a84a515be12f414e8d831aa634042f286930769000e0b980230bfe093c03880370c721bdc18e8355277a000c30e85e50cfa19fc56f829d18964f6c68043558ada156c25283550d3a12741b48d7d15ba191c56b431d80e2093c01180370c7215b42b184a906aa0da456f424f8c16008a038c0230ada158c81c8173004601c4133824f006e0164483856d0ac612a401b856d0ab6043c24e842e849f1384038c5ff0c720f041db826700e2359c6c18cfd053a1a4400184a50d3a361c16b93fa8007359c6c186910bce0a7467e8c490586014417387830f021d8c39d8003207501c6133807119ea117467c831d2172093c68440718bfe099c01b86390dee0f041db807105aa4ef430e867d0cfe10fc25782c318821174622831d2172315c36e8c52895f1bdc37a88890bba17e42578c4118a61174622831d0dba315a257c76d220110fe14e8cae80e30f041db84a50d3a0b5c1aa80710d0e1a3c6b443558ac60edc08784ae80e315b42ad849d06d22b9c55782c51b1a35b42448c20804718e40b98cbd00b20d5421f84e30db639e477c8cd519b22f34666804d00e2008c2ef46db8e221b6c56f47119ace360c5f18d4f0bce1b7e22a871089c718e437b85f50cc21a5c698443f8c72016437b843f0bea439c330867f0d2e138c73c8bcd199a300438e8cdc89c70a6c60c8bbf20b6303a21fc059097a138c21f8cd91b061b0c6a9443f89c60da401e8059053a1a4466a8ccd009a177a1aac173197a016436f843f06aa335414e8d8289c701645e6829d17cd0d5665e81730dbe10fc6578059053a09e402c82270c5e17e467086dd06aa339225ed2f91ad110fe21b8059097a) (ReplayFast.packedGroup 6 0x21bc0a8c3e1003d035e11281bb01ae21cc1e5815106d630e41c5883082a317542e78227044a4d2206bc227044a035c32d85de81af089411480d705660e9c0a841bb879a06ea3b6c3911ddd06ee114822507ca0acc0698fd50bb2173c32f8229044a0f9415980d31faa190c0dd815107fa22141b58eef0ed9221696f87a711a23e3c45241bb914608ac4428be1115e06ec46d48a58b064cf2451c36b110a1004601488387ca4f9243dc3fd24ad21be2ec85cf045208941598bcf1fa920ae016882b207521b670482c51c05217e86486c6905314ec2de482198ae0242362c36d05de0c42283c3f918ad0cfe1e58d8a865714d4818415987da228200fc8ad003e004c0ac887317ee173c2ed86c5265a236a0afc32b067e057c0a9c5cf0026007c2ed822502a6364a0afc32b02be21ca19fc36b10de21ca195c85f065621cc1c8836b17ee0f2c19f882107d20fbc9588882867f0f2c410931307d20fbc958887a86570cac42f88730a0e0cfc414886d262622b2436c37b114d20a62c383cb044a102c4108bc51d361e9c14f903718151db61bd837511450cfe19f850787d20fbc9588884867f161c5fb8f0286570cac113885f1dde0e9c8bc92b1067e21cc112876c865721b442f8eef074e0f8441482271dde0e9c8bc83e10a6e16642ea85cf0026176c112801d0da6486c2ab85890d7a141c06e832b0382046a3b6c587079610343b68f0290db21cc77783a7044e217c8bc92b1067e21b244ec229045632c465983c491170f84445415f97ee057c79a488d870624a23b6c6b30f4e1db4195486d8b0e239c9d0886d111520a60a88828911708ac1128327864e21de63e832490db0f8444d485f90e621b42ed85d50da221bc113822b06d60dec1b0885f115921be1e5884310de1e9c96f840b110a0fb48f788a090df3e3c8fe88da90db176c2ea86d110e60f2c115822511be22bc436858707d61b2c9fa8e9b178a20843d386b30d6e1d444568fa902620cb41f0889b05423a02436c375115d21a607d8fa08bbf19dc2ef48638afe1ad428a93aa90bf0e9c777485b8af221461e6837b208e3fb2427c57926ee21367fb92c0909730841cf922c908f0bbc9164821a442102a378c5210d961bc23a1c16f17bd1bce1e583408c5f0f2c31743418b2a15ec2058e9b0f4a02ac7c5820f01c2045219fc3ef07d621f219cc5950a620ba62bc85aa853314ac9e94209844e08a42008820839b149c27141bb87d624320cbc5791e05057e0af884d109d057e60c8869114d054611382292465024610481cd02a20fe41fb83fb07d20e9c2ea8019003e176c369889b1142057c0488197071e3bba048c227071a02420afc88503c60a0c113822b044a210c1c6938702be0264192806f05d22154464813102c20ddc2998e4f1c96397c0dd833f05321d343a140918de60ce40488e5286730d0419c8efe8de73c3419c8e5885d3006400f81c1032d08260a883f7115d07360a883fb110a07340af8842839b05441fc88a111360a0c45683cf07ee22bc17781e307d221540b081cd05d2038410442e987f222841fb88af10aa058400f801907f6065c1138e3b058638020e6c3f7115e21540b0801f00320fec0cb8e3c82bf02540af41518b9e176c0a88f850d7e226c5fb822519c234a414d829d184a364424d918282a3173c2ed82e911161bcc0e6884707b60f7c20a884b0d7e05445fb82730c861a8c4288e39181e04dc42d886e90970e4c3794847839a0ba4114822b078a0894647829d192d073637982290032007c11581cd071e3e0c1ed884b111a0f140f48877032e2f0a0e6c6f31116173c1138013045200642ed822b039a0f140028c5b0d7e043c16a92d31816349c68282c318a107362e785db07be1afc6058151072622720a8c013003e07340a846f39136105c44582e907b60f7c32485db261a4b9437985d50b9e004c112801d115218dc452809901a91bce2ed930d25ca189c0098225003a18d480d8c0110be21b443186b70a5a15e4452916701aa205c04a87230de6211a600c8ad0026089400e8c011882035462988a49803004c00f8151044a301c42a48a5914a0a8414f8ef0914b37c414e8df891170ba44458c01083e0f7c1ed88a4980f04dc60348a58b9e004c00f85db044a057c83986bf114a302c753829d1d0522961128f2b1dfa229471c4c079c2e0a747094c0191161072452c29d180d222e17482290456222c1e2888b082e08940f385cf0026007c2ed8c8f192e0a747c2815f20e6302c35f889d980e388a445c415270d208607c82d485d3021c7e782e907be0f6c2e78013003e176c445841520e6208435f8c7e9117176411380130452176c112801d261a107c63792e506aa03540878e9f1d5e39f47468edf05aa381c18482c3113920861ef83db0026007c20a827320e62084417888b0132229463585d90b9e08940558c010cc2045c35084a519220a6c74c8e9d08a63a5a648ce771cf120862e785db0d7e089485342e987be0f6c20285cf044e004c00f85db044a09d413c815f082a41cc35f8c7f18d6438441782e9104131fe11290a710bd0ba62ec85cf044e08946d181371c2e385470f804b0cc21a5433f82e91c41057e113822502bd31be2ec841f06aa176c1128de31d5e39f460092e511160c2476f4c5b8026006400e81e701aa001262bc22904560f747ea93a70789))) (q (q (ReplayFast.packedGroup 6 0x474411f87711bcd08ce77286010d1231a202ac0431d0200b474880731db63894017824b1dc21a3c61d87630fee015411f8db480ab01cc76d82671d6608cc75e912500a908ce3028c6908ae08ca11fc0731db6010c7408e25005e30ec3b587310d1e00b474891b1047e416c2318e471d7a317476a424b80863a040168e9100e63b6c712802f04960b1c772861f057e17942fa90e71bce02848df829b10561dac24387310862003401b900d1b6a09fc11f83531c8d092e1258ee121ce379c40186931d95092e3478c3b053a1fba021c0731db6389402180271b6a098c1254043808636d413180431b6a01cc76d824b9d2244043b987b704963af40298eca808717f402180731db638940f281b11d66098474891010ee61cc460d8d6e83cb147c74891ad03ca3af4234826108f3228c76a41e5a35a113c8ed8729207e011c88640739c4a01cc7058ea508f23af40f28e91005a0c1c74041e5a2fe36d4013856b060e00f47408de7053609a4759876503ca1d9c8ed44799d963a9423c826b1d2200b41388e8088f338946da802708aa437c74882691d661fe4117872b0b821d8c13482651d66461c740422f88aa415a039c0731d0208bc5ec8ed4845f01cc7408307045e3af2183c46b235908be0398e81045e36d41328e911c4a06cc013804b08b24332117c479235901ce7658e250ad23a44752802f0bde179c76a847504d636d41348eb30eca0c1c2168433090e00f46f3829b045e1da43b587390e6201ca2f3ce250ad23a442f386950ede143c037845f036623cc13481de8d2b143c71285e71d4a00bc227847908d636d475e81b3009a017c5e089850e563b94770876305a61a5413485b11d6623bc47c82e103c9179e752802f0bce3b5436f844f08f211ac6da811b1d7a06cc02689850ee31ed477046df8bce3b5475286df0edf09ac6da46df805e01bc22f81b302360004873872b1dc21d8c61d45e79d4a11d41358db5023600f4873856b1dc23af42f3829d0dbd1d960db81b11daa43447124569805a3a92119ced5217201563758ee6805b00b475e82331b6a45fc76d8ecb0d2615a470584a51dca0b1402a810f1006379a02ac2331b6a00b475e85691c1612947728ecb22fe3b6c01b846d00c208b4123890700aa117476a4569846636d40168ebd22fe3b6c765869308da0b0c88088030ee2379c3c290e705ce0a7477044ff894a3af2126c4a51dc908ce025802d1d7a093476d82332182440477284a51c1508ce014876f1f2a1d8c11991bf1876113c6f390e71dc10936014804b005a3af423584ff0ad2382c16191b10e561ca43b18f951876093477085c121ce46246f34569805a3af425285691dc913fe27f8ed508be3b2a27fc02d1d7a11ac2f786170052317c9568e251c8e08fc0d2872b09fe1d8c77290e318761a54770402d805a1d946da84551d951d96016844f22661d92016c809005a36d2404c02921bd1d9676d85e50eca20246da80290c0e3b2a404c765005b00b476547659db6114c765423380521ca403a402d805a08cc76d402d805a379c8a6876508f2439c77082730bce30ec14e8eb3005e08c4712830923563b9a016d1691dca11e48bd802d0c2630ec8d38ee11dce1a548cf41338d2604ca02ac061045a091c8bf846d1db602742f2880904ee071c02a8e4691471bbc75948a18af21adc4038fec8d630df435b91eb0d6122761c486d48bf7085410985550bf50676008800d0339226e1eb82e526e61bfa445c1eb24924a72442c6791ff2203a43fc28517c921f61e5902290df0dec164486d87961e943d38f8b0ea23dfc0d481f490933c646fa431d8dea0c723a1c3f30e8520fe2c2926a906f04fc7db441983d23eaa19dc04b083108ae115833a902b168440a405388a6014a418c05919b10d261fe834881b3346c06c482f8b3e488a18bc14d062d0aee5f482ba905b0f8c9d446b1879e35aa320c37723e9090e2f582428627016418945d587222e3a222c2fb0d61104e2cf905e859342a42d5422985f205e484b40d781961902069c69b08264c3200fc89b01ae007c1ee8fd5045208941598151018e034c2ec85cf0cbe2284113844507f64ca42ea8697059221b22eace93058638320a8c3dd1faa190c1148225056602ac2ea401f913608a411281511faa1d5c1f2801e83774bbc5b8415181ae226c45e8151074e0fa40dd8229044a0acc05586430cb620b441b83cd0b061bfc40e87ad08160dac1bd8eef105d20b6114822511061756635887282a3190c11482250baa220c0a888728bab06ec416844507ca17520ddc1bb105a0b8c41f41bb844a08a40dd45d587da21cc3218bc506d6222c00f450786d633fa222c643010e3f3c1138c95197a0b1434b889c81af035c45e889b0bb2173c1138229044a4f9c28383dd21ea0acc2ea89950a0e43d411393e7088a1a5c62745d587ba212443740d79136035c2ea837f10a917562ea81ef04520894418864302a3246c40d841116e202ac0a882b2906308a40f782250eae007a2eac5d90baa173c11382290bb608ac112887303ce0f947ea82b301a6197c41882d71aaa212634b8cbc906321cc1f28fd50452089415980d30c860ff42008831079a2212418c84910fe21f46ff85830bbf3d543d340d79136035c10485df186220c41b58c4090630f2c112840b206e1e9a2efc2250452220c43941bb9106) (ReplayFast.packedGroup 6 0x4142280c425084e1e2227fc3d91879137e29392150c06206c2a587c5039913761ba837706e2269a033c0671d5912f618391530151128e6fe884888f3050c18344718b3a08bc3ef446b86021adc3348eb0886f165454f43b78a4a2a7a1d2c5a308fa163408383a5076e0ebc3ef826b04010e960f38fb90ae10d6e1f2820286b3166c88940138026222a1aac0130c490216009808480e3004c038433b8026140219bc01310090cce00988888647004c80c4307802640ba15ec013254d09ae0098f92849b004c616424b802620b2124c0131a2508fe0098b688467004c6cb422f802646da116c0132365089e009866c844b004c33d421d8026171a104c013105d07960098cce838b004c84f41b7802640aa083c013020d03fe00980fe8357004c329415f802619c20acc013257d054e00992c682a3004c92441338026170a090c013217903ae00985dc8043004c01040df8d061a3479240d38aaa1f7a059c471223d02462d290ea80e718d496c401f8e1e3ca2009c0df0122007c0398013070622f442a88af095e236a00fc0df0b9e176c35f8bf7012217642e782251d463ba473f801f05360a7414883d71bca3b7c37d866706aa207405980c9261a1eb49c288328123024462280910522007c1ee8fd519323a9c069882081bf037c0a8809081bf21cc06f815f1179037e11287091d4e3a0c00f829b053a31aa05ac6cb004d02ce45e8c3102b20824421409f87c6244a03cc0c90b1a168c07d85fe803b03246bc40198c8e2f12009c5cf002600642ed801d0d7a358c0a940778af2486490a407387c61db2034c37b0fb1017e2bc87b080ab08ec33a405386b60d641e24047809e028438c40439aae1f7a017c2f92505009e0218db5004e3b6c017826b1d2100be0138edb008636d41388076804f015474080431b6a00bc76584771daa113c0238ebd0c0a009c02f87f5207e44240298e471c1615a474882270c4a3a940998de680bf01547408ecb008e3af45f78ea480ab00bc0218db5004e01547738609043a0c8c392809b02a9015601780431b6a11dc02a4047808636d48bf846d005e3b6a021c0431db6011c740805f060e3af202fc02700863b6c0238e8104de3acc020805f1c8e0994748804b043e434476a81b7044a04c465b842308b201a470586251f26379c04f802500021c5c25e91dd0e561ca426e87371f2a434c19b8333024246f424380b3016a0f5414183a480d3011c74080431db6009c1328e9121a23b5422c826f1d6606dc75287e323ae1dca02fc02700863b6c8688ed5008e3a041378eb300be3af415e82651d21017e01380431db643440238e8104de3b54759846b23561bb47734047804e010c76d85ef0082011c8d28ebc808f009c0218edb21a23b5422c804d086e00a40238e4709be06b430d40478ad23a44113802700863b6c8688ed508b20134023848700520104091826900d23acc01087fb013e1cac394872d0e6e1d8c39d879f1d96017c705822f01d612ec2e08ea505c240ea02fc2270c4a3a948d08de6808f011c01380431db6434476a804109463af43048ee700be09a4759405f8bd200a43fd8309238d010e02f8e9100863af4017844f1d9601e4740807304c201940348eb31c16391c0299055049101e60218ebd0d863a9202fc02f00f2121c02f872d0f3e113c7658ea50d2612ea03cd1bd00ed017e02f80778ad23a0202fc05f005e113c01385fd06360cec6f391bd1926068c000405f9d4a3acc313806f00be379c13e8025005e113c0218ebd009a4744740807300ca01a47058e470356079202fc0770086017a03bc62700de09f202fcebd1d6601dc039806900bd01de313806f04fd01ce75280431d7a1814113802f089e098475980732332379a039cebd00e6017e72381ab0c0a00bc22787b51d963b843a0805e80e7009c0208123004201dc76a81c500e646f203bc06f005e189c287847a808700bc2348ed5004e1bbc3748eb324263b9a017c02723563b9c37580431d66009c8d58ee70bc6010401785691d22099c7528db50052407c92084871dc230ec347829d0ed21d8c3fe87f70c9e171431540738cca037a017c04704ce00ba02ac6e91da9011e2b48e90808746b4740402f80aa36d2016c5c90861009e752802d1d0217f4013904900e6009c0168e8104da11e476d4027805a3a040218e0b00e638946da8027005e011c75e80791b6a3a440258edb00ea1ca47ca860f0499011e6da802f1d2201cc76d8e25004e116c86f402f80e63b6c023802f1dc9011e0238ee100e63b6c0168e810086382c71282611d6613fc22d86050e821fe2023c02d1d0201cc76d80471dca098475986eb1dd62004773404780e63b6c017ce25004e00b47408ecb08c22f0475e82611d661bbc3f88ed4805b010c70580731db638940178047005a3b8403b87f70ec646fc3da8de680ef3b6c1258db51db601542528232805b36d40168e911db600bc116868f18761dac3b187310fee015463480770c02391c772910f23a501562308eca808f3b6c2f280470ed21d8c3fe87f700aa3b84347829d047e092e75e8bef1d9508fe7708037094a11b477290f1090e10ba02ac5e50bea3b2c63d850b1d79011e8df87e11876379c1488ee1093642ca021c0731db6010c74085e500aa011c6da846d1d7a3b2c02990c318f5011e02a844f00863a040398edb008e)) (q (ReplayFast.packedGroup 6 0x27423c4c57920c20ce23c2c52b0d6a47ac8fe40698d6e01a23b9c58b23be080401c877187fe11c40518fe08edf1aec2bf92508edb06ac2b547699c0a3e8c93a814b0aae02f411380d3076204bc116476587ee0e1c87747418f4e4fd2193c3e1046e0bcc1934739846e40da39bc37f05911cd68ff8ff712451cb602780e30e331d447c787188e531e943f4881108160ba437693768e3304841ec85871f5207dc669811d00561cd238bc5870e9e204487d891a8df71c0c62746ef860e4d3a374c7ab09664d7a36fd02127991b0e1e590ec8ce31d3c3f4881116e244542d64665812a076a329c5f90859187e1c092d48b2f0f2c0b78597112d186e1f78e9a8c1f191c273c2e30f61048627381208c1316340f3847d0b3e2fac215857101e203dc263802089d30fec2d084e91abd086e2d081590435033e2ef93f0817f02fc06780208bf7112c9b845e38c92226a273c8dd0a4a139a2eec03d20f9173e05181d7211200c401045c7829624dc93a8307030a01f40eb43a582020e922a9c3e5243d144e0a781068a0341842d544e986aa1f7a273c12109ce221c4228bf30c3e22fa273c1e30b2a173a26bc4c70316051c89d418382f2060c183448d8bf6119607980ed0041109e1fd81c4884b100407f8212884703cc957441b8af221347f6412191ca108c20d81210aa6183c46e88750b1647848a080ab0262123421384250dbd108e28088dc8837178c232859709ae139c20d816310ad106e307846509ae165c273816f11620fdc0ae88dd0b020784090838908360ea4211836289cf23742c081e109d1135e28a88dc88cb221c3078bf3108904862a984d70c1e2374232812111c2232c43a86c30a2647f4273865289af183c46e81ef0b16450409885e30c12078c2cb84d68aa7183c46e84650242154c47088cb0d86144c25a85c70d6a211446987d30f22205c7cd88748aa7154c70c44238d92108a2a9c5e30bba162c37d85bd0a1e183c46e884517e6154c44345e388ca23822a9c5970aa5139e7c787ba891b4f444694423884e108c273446782623bb2232c8dd08ca186c2f1446590ea183c42284650f22234a232c4650c1e16640908467104a19c42c586e888cf119430785e30a1e166409088750b1647848a0922f0b7602ac098870308ce231425a88d688cf109c212857d09a21f543e987bf102e1244323830f113111962f1850f0242108c21284650cca21ac43288250afa171c3ea87bd0f7e119c246806f21c11b7e2be867b891a1f0426846658c1e048424383df0dbd194e211866488cb183c2f1850f0b32048421186530faa1ef433d858b0dde2304232862917f2233a377c60f0b16178c28785990242108c3c8883508ca18a4374cbf9108119ee32987d50f7a183c2f1850f0b320484211886710ca11941b486290e0621c2329c5e30a1e194c2e3886a8ca7183c32988cd0f2220e2329c60f0b16450409885e30a1e109c2bf84d08b8f109c2e3460f8bba22fa2f1c5e30b3216e42ee8121116a162c38b88608bc716642ec86530cf6183c2f188748ca719ec09086530c1d19ee2de87030dd242143818121118218a433d81210dde230233dc4230cf51b0e38188e88c1f04842de870311ae21c4361860e8e2f22e4294860e8df707840f1882510c22fcc42c44e9884e108c27446ef8a522332375c03d1f2d1ba684288ce8dbf407c8e193ba8d8714a446346bf8d723b4a2eec8dd0bba140609085291195139e28084e68d7b1b540134695885e10b400693b08cf73b3c8718eb88ce312d441a466d828608b2332c62908c9194e25a88ca8bc710942f1464f86e618ba19ec6b90679180636a80b48243048428786010c3f177446e41218242187c895887482431804090888711ba2ef48a7881d10ae1eb490793f5116118ae1ba890c8c4b155c3c04601917e187c31286011072183c28a852b1076311c41146258c3e2fcc45f44e98a021f74274461f8242221a300c121117e1094300882710b2162c9178ff30f2221e405588810b060c3c32688190f7e1242300c601117d186e287860f8b0e109c8fe86b5209918264438601866621d2090c1210c0221d48a788dc8bb3162c2dc45c586fe2432282c6b51e0504862e281210a0a16f438188be8a0b1714842850489af109c212857f0d6a135a282c59b108a14142e281e3084e10942dc85730b161e7430488110bb20f6443a45d98bb2334c46b45058b8a16442dc85590aae165c42b88e108823aac8b0881f0a0a03f40c390c68c13233443383d90bb104862e281210b79176621384250afe1e7495541218bb218242e290310ab2155c2cd84050e0e238422091611d56141434c86730cde11ec09080370b7e173436983570fc918262e290310ae60fbc1e681e3084e10942cb879d0f4a204487486ed0815179e04b81128bb317642f346018b8a49ba2f3c8e10bce23722f4c6471235179e21386b50afe133c3e988171f360cac2c588748bc7191c3d145dd884e176e35a857f209a2ef22ecc59703c6173e2a988dc8b8b14ec2e288568aa715fc2a945c58a6a1714470859711ba078c21384251799171e35a857f099d171629a85c50b2e23822e2c7dd0a1e17144704553884e109435a91fb0aa51716213842302c613a22e1c3db1e61135626a854709b1170611d863304fd15ae14283a905f20ad441e8fcc8ad30dec425451f85c6) (q (ReplayFast.packedGroup 6 0x17347f1465fa7ee3eea1b1c3b905120d8c36680ea888b131422245f19ffe17c215cc2b90bee197a0c6c441223d00be0c6802e8be317c430b827c888b1b3422245f184fa17c413a498584f24f5480648db8b3e1f7c0c5810691a326dc4d78ff113ad2326224861322b522fe81980ea833f067c6ce8da7036a36b245cc5c922ad1a0634087b31eb21a247ae47b38d0a1a3c7ad412583d604923c1d1e7056d1b4e11b8d751f75003e9a5800f02ad17de15c85f705651956862867d0caa23222b6c56d22c2000a310c021108a02a20e0c18503821b4a308c5390f0117963a691ca8b9f2e0c517914f1381144e2928b8285cf07347fc8c26848300dc23d40d18cfe0c0414882370c6a0b9c7418edd0f06179468b40658f6a0aca02bc0570c42143c0329393117e090432d80d10b9e24dc1f092b125660ecc7d98106848318849c880d10a723b4476640d18c42143c03293931172184495c80e10a25015e310850f00ca4e4c02b92b90b9d015e02b86210a1e01949c988bf1172173c49b83e125624acc1d9810704820342118cbeb01c24aa202bc62111a222fc31085a522d6236c22790bb1d7e015c3d9876306020a4411b8e830462179423a8edc8c434e443808ed68c2b188430a847a92b714c44e7495987d629ea494c54b1245246e2d29076922316942a18ec0891312246424907a3fa149482948f98a4a291a47bcb4b235226ba479c52d151923a62bd85751451239e5c18b3125d628ba2f8c5f10c6d239695c88e1872a137475a48dd91ba25b246fca9f14e622944c448dd92124c4c4a248db92b23b32468c53911a1235e0f592cc91a700dc02081d691a325648b58ecc917b2a7c7bf8b8288772ce451a813f1725015e26d84390876183402b88bc919f0e5426e90d49123224448288f7026e24fa466c391198d232e23d85ef0869232614482b8918f0fbc97948c587ca00844228149040923061f282008e4f165439346d3908a07f20dfc06f037d137626e86d28e67149458544dd89ba1cca0cac195031a008245ec02709f2392244dcbbd14c9216629c86350f73026c98c4757846e1d5a399c37f06f62692369c4dd13620df4591465d8d6e1ad459542bb86da253a032c70100ca184495993b70af20aea308c5791172064c18d85cfa76e0aee2d587eb049f3e3c105c957177a25b2032c5a50e12019415d824e80cb1104032820b0b4a1c244ad8ed685771c9415d420b81c215e4287820b10b2144e9db85ab0fd63e3c9cb8509922a2ef4488420ba77e019610580650a261c942e785a11e863e640c0882d098a142432e86d28b9f173c308936c8e0314944b6461192ae216c4a245cf8cd2169438490631ee1144e105851280cb082c22785a50e12136c30880bd019a0194289893710ca173a32ec5c90869184693a85138b4a1c2476b831b8a4a14c447b420b8b4a1c24105824f8cd222f2105c0e10a1e15e4289820b017a14e422785a50e120f9426d8065040219742ab85550e01082e0ae889b041501961aa82331d7e392402d80651b6e3a4c308906d183e1ee475a87330636093c74144df91f625b44a2813b09bd144e28988bf8cd2169438488bda0c63ba226fc8fb12da137c4a2451387ca07f42bc85390a1e03841ad85570aaa144c32e86c90a1a0574105c20b1231144e0a385128cbb255c47d896d0d6a0dfc9d546558cba195407548b992ae23ec4b684af129d22d66f686a7098a14321cec39d179922c64e78b7b0b8a2e82269c6b509a50aee1f28bf105750c5602c8314913702f444d48af914e26dc1b689ae915b4a1459848a9893e4dc2453c37306f22c9a452c13b09bd228e29185ae913703340ac48998ab202a2445c49f0a1922262928ba0910f0f1c98f48818fe61eb49794865830a2192422c0bd108921e633b931c90eb149429889d690e716943848ecc90e30a14159486b8a4a2a02433c6bb1521123e292848e884312cc210486582f60082247c4b70aee1ad43239041102e206440d87d30f7e1f142d4854d0a96123c9348c8090c348544a2485f85660adc2f591e4908f0dbc4234859905a4ac41d892b303020404116866d2505215e1fb930490ab0fe4877484d86322eb44ec444d802e1132425c31921212126207837f13210a8e3bc83c707da0a0c1519332908b0334010484384322a8a355c52515d504ae355812b0995210618c853f1e450c4635c813b06211f0e1fe87c2884b0dd461c40ff85de0dc491e404388020a141f2882d0086109407f8227231e3e42021c1770286010a41ec3d103ed1afe29286be90771734896483980ba068241ac3df250120ce5a786bb175d20be7c787e526ed20b61f2935090573ebc85187e6904f02fc7fa4825817a155c1168227025d208e7fb830e90431d447c4480987ae1cd2402c5551a85200e3f58f8f061e2bd2400c14b03b11ff6323864915c51fc60a480cd27ad035606a87f08ff70fac5b547f98dea3c123fbc3ef15451fd61bf93728243217c63240478242011a1ddc12107751c7e090871e80170484005471582421c521a5c3f907ba0a141a58fd68fe3490463147ef81b61c0c6f447e58d6a2eba3b9c3e30ee51f8e1bc884b175d1f861f68b1c8fab0f5c3ea47dda116009a3ecc6691da508768b1821c8fab1cd45be47c18a4e2eba3dec527162d1eee098838105e61e8e35393de8f3f14c49e0479d8e6a) (ReplayFast.packedGroup 6 0x8cc135878126d2261c54e88a514e11e062878781138d10e625b89e3154e2e3c528433b801e08142bb833b132e14c45f98a5f27820ce456587eb1f063e3c9428ac0867715dc5f98439018e4f5c08b811b10ea038402d93690676237a21cc875087218364c484f9a71227ca21cc4b30aee16542d587eb1f1e32349428a351832287c4629012801f24440078057124a10e4187881b0f8a0c6c2d7443980ae23b49e187eb1f1e410435a8926801f21d476082050b3e19fc488805709b6169400783fb15160f7c9058d430a8642ec3ef8559089e13e476691611d6e009c34c86970c1a10e47618ec50f6e17848e6400f801e313a628c30f1255003e10283df0b3e244402b85a50a8642ec7668d451e2e4f5c0078477051d313e4888a8b80ae2a2a622c30f14bd310e1878a5c987b0384616c15d15412b8e1878ab0858f3a641638ae2922321d41028911185a15dc2d787eb1f1e30f46218c45029e262453d8a9f061e0ddc35a8a5f1d523b24063831f27ad311660d83fb0b42357c07687df01324d8c0ac4c43840a244461685af0fd62fcc7c789f323fa2a7a61ec5af0fd63e3c2bb92b91f06306a616cc3d185a310629889a2987b30b42ca8207187315dc2d687eb1f1e268c4588fed162930c62878aa0985b15dc1fa872701c2309604c81189817302c4c44c2194e64c545534c1f8cb2347a488d3b51221306e7f68a72983328949e0897a95c703845718e98982b0c3c5034ae385862b8a607c08b0229271e25984b70a62271a605c9f31b3629ca603ca25186e2b2a58acf8315fd2a5e52f8c3713e52a2e484892b063637ca47fcc4311fd22c658393c114d10dbe5fb8a98840b0dbc1028b15116128f654b84b91515069e0d39154946328f425c8a308c4341d4310486d83d64cea188c37f0621165e1f985968ddf0044377466d829219b23d9c57b10d90dbe243836e8207431408143218d221eca18ac321062920061c7880098070f84927485d8a2221722e1c3f70b8511c61ff84709803145c944495987de25625fcc05712dd11b623690b0911b0ff444642b39fae0a141fc929d07ba0aca5f8c3cb1871225e1f788968de30ddc378432387c20c8a303c4610c0d1d061e5873686df0dbc3a0820510e62fc45fbc59517812fc6439837f121a2a7a462c099051d21ce1f683ef14d1122631c8a9e86df1d04439820506de015c5f088c486df1694384836f01f6064c328837f09122434523448986fe15dc2448e9a97df18e45c94be187da24f23a0c2050e8226241e6859517bf1cd44eb474190e608142d2870911f603ec1b7819312f626dc6468740978315e45e04bd98a620dfc1f78bcf8af22f361e682c897870f2439b4bc1879a1cde2988736962b0fb458a4b578af60f2c164420596f621cc10284b316e508162e7857917822dec95289bb0b561fac3e88f8f15122c3c4ab8b83115a0fd418786b507c6335c56a80e1018e06345ab82049783173c2d2870906de255a5d6c9eb229e2a025c7c33916fb0f6464587ea96d3191c99e4b5782621362595c3cb1f02069c96f420983ca0822472c3ed11c92c8e3d6855080bf191c02f4ac3861e2b0a58bd0410d6a2d5a3a2c74500152b8e08c8ec7223a3a22462c92b059e2312546c2df140d25d661b8ad488870ddc2218b8291ef0f2487648e585be2316326805e916b1ce43f5489987c21ab2430c3cd0a620dfc9ba45ff98da23da2a8c3ed05be4b1226bc3c927990dbe0a788e4869703ec5fa8ad7074e0ecc0c58191060e49dc0fe8159006604421a4c3c912e90cee0788232851b05447dd414f8b42135c0a780c1016e11940ac821484b31aec1b782ef027615420a7c5a109ae053c246815908ca07020a7c3e3029e07f20e0cf91076622642ff4103a1260cea02bc0570382040c9124255850a0962081c05703823a3c02b8b010382040c32d83f907ba167c33b828d20be09549f3410380ae2c042bc81c106961694804810319de000c1a4892c8697021c1a5929c84b7026c31a825a8edb40dc48446ad9f1e1db231dd3c1129d070602b81c10c763ef402b88610c77015c0e0930507ee0fec2bc86ac8be7185c28141c180ae18ec4628ae31fa60fa41d983b1188e4edc2bc828f0e022f542d587e91f16167c49b8057071e311c9db83dd12322a3410785f30382052c0708621089622d2571c057118a218662393b70af225b438085ab0fd63e3c4304a8d921229b64b688f187b21cd2356c6ad1231231602b863b07ba137c1c682371f0a3e0c1d993ad056a489c34d9266917f31647b2487187b24f62410c3d90fe3165439a476da4562082356c94f11f60c6c9e0467580920694644463b80ae2c048f680571602411426f4261a00e30bc15a4253982a0a14130825310e219d442290330355184637a81ab21e917ee43286108be7120c2ac85670fe2450443281cf028617ec462434d8c76184c478432d8be60cb212dc39304f909561428fe52662095445f81b684b3096412d92e307890bee2bc93c0820719dc17d810321050d2e3218bca86933f5c14283dd069a0d2c1a4834f257a12949f342fb8882167c1fc828507ba19dc840916121064f9c2b6856702120f1412d900b14da1ab4445425b85f6096c3b64a6da016478c28649d99fda4104189c6b514d90ace18982b2934f17ac97649a5877204bc83a4995939e2a649e08b629323)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x292c4f9851d0836271a0afc33b0aee069c39c81e9080203e43e092b70a6216ac3f5875118da25d45988285200a32741f08d2302bd1f065f98739867615dc0d389030e7214c42d587e90fd63e2c3a88a89170a2d040b18397235222f239cc1a712061ce440787eb0ea23e3c2bb8911188a2a446838c308e73069c4818577122214c42d587eb0ea230dc5388a5a8b9f1f042e7433b834e0cec36a8739149602d45124739834e0cec36a85770e720dbc96087eb0ea202d460347398aee233c4ad92c10fd63e3c5f987391159256e5f98b84919f1b542bb85311162173c38bc667016a29ea2e7cb6b27822a8a19dc1a70676173c2bb836f25821fac3a889751f062a421b7d3a515e90cee1b7833a8b9f292c517841b1f06287a1b7cbf30b9d0cee2bb81a70676292c508866713e50cee0d389030aee0dbc4c08a89186616ac1ee8a7306761faa1b7c1a7120615dc1b7853116fa16aa333c3f516810dbe0d389030aee16b43f48f8b0a620dbc5c29325161d0dbe2bb89030b5a1fac3a88c6d07ba30e41fa8b41169e0cee1c086ac834f01940d389ce85b31e9438b92c4840b15e49d041a78cce0812068c3cb0af616541f780d10b560b240d39360840b003c0328b7b15320fbc1b7400f80ca273c0078219001e0cec16c806515320194102800f0a6216544ca8a3f1866187c5a1464b86723fdc614433b8c96003c19d93eb119d192e325805700ca2ba44ad83d70b5e1fac7c791ff1741192e00793eb0677019419d43a18c960b941d048cfa28a3b42333c219001d0196007821900c9193e5038acb15e20fac32746338c66199a3aac3cd27b10e861e48fbf07421d52241c0990235019624180651311020604081188907233c241859500ca15dc4e089e3187e1fac7c78b68919f120c032800f0b2a278c61f87eb1f1e169462985e912f5011e09e8135008d120e03288fb09061654032800f13822e3c1f787e90fd61fcc1e68f8b1f1e1eb49e6820f061e26dc070887f132d120e241806511f5120e00780650b2a2e3c3f58f8f061e265c1ee82531fba25ea133c677259d06d61fe8f3080cb01940da93b70aee0c6c2d541b580ca1fac7c7805718a1019600781b500ca099c5958a9684cf2c5c58a406580ca099c46781b509062cae25b8aa694a72dbc1728a5290c30a14441448392b22182032c267119e06d4032800f0fe61eb44ac93f114e603f42cf867724c6449c95084830495099e13381b515112c562d7852f1629233e46781b5165612dc54b4b2b801e2a9c54b8b1789662c5254bc9810b5d17de1fe81e707ca0a140638fcd0bee1fe40d5815f20c9233e3f58f8f036a0194467800e93b30c4454f48cf8aee31140f383e5050a031c4418fcd00b2190c7d689d8862b03bc07a8020836b15dc2ca93b3036a0c5446787eb1f1e16543f48f8b20522dbc2bb8b68919f0c542ca87e91f1640a41338b5a8f6716543f48f8b20521fac7c78b16862b1c4c0328267001e31743f58f8f062906d60da871387de2fda16dc3fd03ce0f9414280c712be1fe42fb82da836b099c0da431587fa079c456830f15aa0a146088315110506d6007857713764f0462d8b5a835f45f44fc40d1879603443d992df0e9e06bc38940d19f020f2c3d981b525bd019603280d1152e01941338b2b18b9019613380d1001e30bc14285a5119e0f8411b8065056931762ca8577276530be00788e1850a21ea068cc5d04ce23840688c5d185e003a470ca7b13e62a241f5848881a33174133800f0b4a1c2406888e0985f16546188b8e81a31c2475382bf050a0f840688c2f0ead317662d800e96571fa43f587f31f161d443d689751efe2cac503837f18b925d64ba8a2e98bf30dc56a91af15e1317661b93ef145d316e07e92c285b30fe416c4c5780de0462629c3f912c71c147fe426784ce003c1fc896305b32c047fe4267801e0fe44b190ef01fa19dc08c826705b1094e1fc90ef1ffa0f7c4af82530d2e4f9a627c0fd0cee0b6413486a098631fa43f58f8b0ea240a46034a97954e2a5c25b93e0962b2c545474b8f8aee16ac9da8b1581fa19dc838467187b215dc3384a9198da30dc5604a8b8fd21fac7c58751205231b45934a71a5c24e9456083d9274a14c42bb833927821fac3a88f8f03ea3e6c09886b31dda2b2a4e3cc190c3e287a159c0ab0565258e00785a512c61c1491291f907b6172c77186470c9a13849708a0492c7003c488803187f203f433b92bb022e046401880dc92230fe4142929091b7123c4eb48c5954e0f7c2478a9e8f6f05841bb86dc8f03079434f4755986e02c4799430587ae193461b80b10e9e1d548b287490ef60c12102c57b147d003e102800f12cd137e39a8a9088731cd44b142a585060b841524205840a2fcc007833b8af2256c54c8595132a16ac3f58f8f250a3e0c5a1400f887224f421c833b0522003c2bb82050b3e314476893a51022206c4848f8b0f8a1edc48c83fb2416137c9ca88da8873081421c82050676003c2598bf30aee0c3c408881710363e2c3e987c50f021edc4c085ab0a9610dc35a84ce8f6f16541fa820f041a16ac070815d18611e06547833913910cee19d805712550cee19d820508732fcc53489a30aee310419c88b10fd63e3c9428b1486770cec007820517e612dc21c8afb17e612dc2bb8c61018e4f5c2ab81170236038407880f70066) (ReplayFast.packedGroup 6 0x15dc0d38033020a07342c9851d0b561fa43f98f8b0f5a2ffc16a821914be23dc53d42d58b2614742d587f30f5a194416a824b9596154458341cd96d62bd41b983c9039a239458e41cd8ff62dac20587a51f16303442141058aee04140e6824b12de253c16ac5930a3a0dcc2d582c90fd20e643ca864084970f94063824b0b2614745a085ab0fe61eb416a83119c0a31840fe8555028e11940de42d59bfe29ea125c0c707ca2dac5d785cf06e6149c70281fd1bfe04c40a387a90bca1232082c1cd114e04120e6c3e907d619444ac894f050a03e406382d510c2098c08841058aee04142c9851d179904163f18b4e8067091c0af8577034e04140e680330622164c28e85ab0fd21fac7c587db1f1e2ffc628824b05e60e0c4468c230d9205742758a9e862325bc57a83430622092e07c8d4108462abc2aa8561031212f41254311879215dc3fb8736806704142bb83110b2614742d587e90fd61fcc7c58f8f0f5a2ffc1ad80331256154449e403388460bcc9bb838321321acc6b180ed00650c462bb896f15ea1f841a18bc2839b069c0af8247020a15dc0e685930a3a16ac3f487eb0fe63e2c3c687ad17fe0dbc4a293f1073e0c444b6436f86de0e7407c8032873b29cc9f8839f13b10dbe9ac835b94be154453441cd820a25bc57a81cd26b21fda0e6c343079215dc39b41058aee0f940e685930a3a16ac3f587d1020a0e5c4b682f3070608dc192929918cd0b6e06383e51c0a0d6c0fe84230ab6051c83a8c34820b07342bb85930a3a16ac3f48f8b17fe1fac7c7836f05b624644a283c7262a1bfc082897285b717dc16d80f918410dbe0e685770b2614742d587e91f162ffc3f987ad06de25145f093f086df0dbc9f883ed0ad22c6a1b7d35914e507364b7834306de07345a78397818e0e0c11b8fbb27ee0a1c119807f04ae49121b7c7e10fee03e416d4343a6b2240a0e6d3f10f561f140e68bae848f069c0af82470aee0d0c2c9851d0b561fac7c78c1502be069c12383430aee164c28e85ab0fd61d442028c5e86870dbc52542478aee0e5c1ce85930a3a16ac3f487f31f161e543d68bff0832110c48489f314222894142840101f20dcc1f5816505aa4b9c1238342888716ac3f58751079646a43a083eb16cd10662c9851d0b561fa43ca83ed08320e641e58641144910661f68736873b292c3fd8b6b06e618bc5d74397872e0e742bb85930a3a16ac3f48f8b17fe13443f58f8f05e6110c4f98a1108320f3437f864321e9110e2bb85930a3a16ac3f583e105e6110a268c3ed1781110e1c18c2a873b25bc52580d115460e742b58b1c873b0fb431c8bae872f0e742bb83970b2614742d587eb0ea2110c2b287e91f162ffc38b93f30e2a12dc268471793e631b45394715873a15dc2c9851d0b561fac3a884430fd23e2c5ff8c0b0ad703e443f4565928a19e448444d18cee2d4c33c8a5088872bfc33c8a10872f15dc5a78a4b072e2c7463687f70eb2207498a900917710e762bb83ed072e164c28e85ab0fe61eb49f88741143d0e5e5a78c13149509563599376837f3e3c1e693770dfe0b24359864306d62f6a082c643050a0ffc1f281e71f9a0ad487a80bd04aa0f1416a81050ad5057e0af81bf0b4a1c240d3896f0a3a1694848433b8e1a42420dfc15f037d07fe600896c837f15dc0d381bf03fe25ba159c96f0c02253a0ffc5930a3a16ac3f68723083625140ff83fb21de3e0c4b6836b129e1b2c3c541bf8aee069c484896f101e1fac3a88c37037e24aa0ffc51d123224b4333861f127906fe484880f0fd61d446368945046e1db20afc1a702be06fc0ff92b7170a2e2428e84b705660cec8138ad486774adc5c28bf5074e15dc25b85a90fd61f44063833b03fa2e0c2a7813109a10cee7c78b8319a6130c1ce42b3834e057c0df81ff256e2e142bb8b8915122d041cb93d883ff2fcc0d385a518a615dc0ff82b3096e0cec28e88b10cce231219dcaa30eb62daa159cb6f17722a9c28e93c083ff16940ff42538e2a1cf20ffc3f712c506fe0df81ff0a3a2fcc517880f0fda1d349ac8b5b02ca110a0ffc1bf034e256a0dfc15f0aee069c48181bf0a3a16ac0ff87eb145e2e247c785e883ff240c0ff82530c0229ea129c5770a3a16ac3f587511682199c60c8c3115160e5c45882b303ed07fe481851d03fe2a9c25b8f83181507fe2bb851d0b561fac7c7875116820e5c6698a5118da3e0c5a941bf920615dc5dc8b8514962a8c61f87e90fd63e2c3a8902918da2dac7c18b4e837b08542b2811080670ffc7c882130aaa108c0c48307101a044401981fe82bf06fc10c815e816b1b5405a8b5a82bf15dc0d3815f037e06f495b85310b561fac7c787170bee257c32187b3151106f60de80f91a822abc2aa91411fe6048c183805d023106f61fc90ef06d6094c2bb8903067614742d587e90fd61fb47c58f8f0e9a31140b18c73037a038462b433b9206094c39c41bf834e16940df853106751c5e1878ad486771c2484841bf82be069c5f985770b4a240c19d851d0b561fac3f68f8f0e9a06fc3e086d50e2e22c23e0c5771f06306c3338ae2837f06fc29f819b1c8205940b18a7a8677240c2bb833b0e73200c2bb85a5109a16aa040c0f701010cee48185a5109a16ac3f6874d0b9e06fe06393d702620fdc877836b037e046a0afc33b034e057c5178bf30aee)) (q (ReplayFast.packedGroup 6 0x1694384821f034e0e74165897b0a7e0c6407d9359062204647078841223a0b0c78542cb83de173c4e7421f813e0f34165821f151a0f34165821f07da10343d587c512f6292c2bc836e843f0fb42bd821f05be2bd416a899685970b2c54684050b4a1c242d280fb11a10b2e1e6821f05be193a10fc3ed01f6087c16548f7846e2fc21a1c2df068519561f6839d034e273c4ee897b13c615dc25b859307960b8c812461d81960f8407d85a321e61b1c30e86550196307c47ac50b02291df69ae80fb0b462b5c0bb817d0ef903ce7d19275018202dc079477d8d8e0af487985e7219108161f6820514a10b362d180fb07da081c23e84ad0cd6014416582e315f501462bd83ed05be0a0c2a8833f0f4a1e9c3be88f50ea242849c080a100560142165c33f132e04e4578421f8af60fb410382df05062efc2a8833f0f4a1e9c3be8751270200ac05688f500a219ac901839d139d014616582cd043e014247ac1e1023e1d220cbc197127923b61ce89a291d70f34431c7351635093e3658862832f093c1e68197123a2fe42c98735127d065e1f682df20c6065a470c52d0a4a2e4a3b4c575148d093e12783ed11c22fe43b48593178223ea470c405059e2382127c3cd27260fb41278bf907c2164c39a92c10a361fac5e7836b0d5a2412127c405059e0f3420283ed081a093c3d348e1880a0242468cbeb0a864ed4791464fa572193c4cb48cf8d5a1faa43ec57b10f9231606481168f332f8c3cc9326917b161c16c8bc526023a6a41dc83b099522c60bc93088e5b0fbc80a87a50f4e3e2c107872d0419229e1f7880d8b0e4e823eed24706c71fdc089425d8b1a2032129c58d0c1106b670e8e11035a367211fcdcd1b96115c6e04227808210c2074c1a30fb90146028825301d107660ec81d5042b025c29e412f87660e140c389371a6a0d8c12e907481e7089c2ab85550fbe08541d880f308ca08fc09748a1812a0752447c3a917f9210e46b82bc84270ffc21182131086045a43bc0951f39212e1ea927a8eef0b843bb484383120af2407c11b00620af2406c60920790a660b0837705311f76290884c8f2703ec2d190f302061b1a3c1c8370f261e0a151c6d50fba2db20f8c751054607c2304c0c908fa18244ae47b38fc602243d94803812e40023fdc3911e1918860768095028a0752246c0c708ca12340be86208fef03dc01047ef81fa440a3f1cbf515ae0ecc0bb817d044e054492347c181fa1d023d9cad701f605dc0be878d82a204423c5c53d03b91e0e1e892fa8edb0e442d8475f955e03e40bb817d02a21d023a2c25105a221fc1c587448eb701f4010474581ea03bc4b280208d8b04fc3624741812a04420a2c145029a0082362c6b90d891cf60ae914a8e730e2c97b465f846e0e4432f4737850e491a111c539154105063a281408443088411187488df720dc91891f08ad71104840832a89a7130c269456185e2002a255c19b1cb512460558490806303dc94f40198032278425585610061019e03384ac8acb1c0c9834561a0360dac381930507ee48444bd89d70d6a411446840318956278400c803111ea12ac4f080190ac21bec01885650fdd00c62b086fb006115864e785df20360e342b58561135e26dc4bd80ff13ad15ae80d8703071a1cdc2b5897a8e6f162c4d789b70b760d1c2cc89dc8bbf0e1c80d456b83c6265c4d189af05060fd418244ab803212ac2b589c10bbe273a38bd3210ebd1c5638a8c790ead177e80489890cee160c42889af079a0a1498e8757136e190c2ef93cc8ad7270447d89e10ad612aa38ad0cf0da6190c1b58bc48da708dc7dd86d318fa4fda2b5d22f134625ec1f692f5079a26bc1f08237206e1e9c9fa840b136e0dac179887718cd12ae4f084ab11f6273c4e089970ad6160c8f789890b1621444d78c750c830f8c6658147060e080a255c6411372263c4cd82df202a12ac3d346419346265c25e89c085b7053c16d44bd8b0612f231cc36b0d59165e1b685968bef16149c045e581f6045a275c09921b500664f089cf0032278c27585cf23c247dc055813107be191c2c1899707ae0c3c40c877b24ca268c1fc906f06d61d947c289b7246a26ba2e7c9970ad74e944bd456591d602c4476456186662622275c8fb139e278c323922f12f617a4635881b015610447d4813113ae04fc4d7832d87c208dc7dd90cf0f060ee419644d1823a0eea25ec2df07da295a255cf8f079a47fc4e54019803227844e089cf13c60f34669881d0f5a34bc4d184ab07de26248f788fa8957160c9d088fb245e265a221c7071dc5006600c89c1139e25ec4f185e9274a20744cb88fb0f5a34bc47089a28033273c00c89e1138225ec4db89e307d6161432388fb0f6247bc17189a28033273c4c48019136e0fcc2c189c112f6278c9d28647132e1ec463582e301563fbc4d14019938225ec4f18959115e006220cc39f0a8e4f021f4c6cb11410e762bc839c873f0fcc365815a873b00cc0d3839d174a0dbc3f58f8f177a2e821cec03316f6069c0198ba506de1fb4391839d16862e8435a86f11f062d8a1cec1a700662e946008ba0873300e488b431181f62b5c89384ab1a36332c035823285b70f9406382db06210dbe2c9888e86b70f2425b82e5279d0d0e1718a0485ab164c39b42478b262f020e6c1a702bf16944254105851606d2019c24702be) (ReplayFast.packedGroup 6 0x103e304916f12fe2eb454092a50e6a0f5c8858a5485b727cc244898884bb33a47bf41419852279208ec3e304b90346408881b1f161044106873d1f51017e02f8bb9085617fc028840f0faa017c5c282e307ea165427482db0af603441e5833f081a1e943d38f8b0ea2083c7bf938101c6039408e802b0a4a23540a044e9970a0b8c2ca83f510fa292a1ddc57b07ea16549b08cd70b56013c07187eb1f1e1c6202fc42b0faa01442ff840f0776017c274866b079603441fa85950a4a14b45c889d50e523e2c3b0c20f1efe03840ae82228cd716541e68735148913a62ca8a510af64aa42d580e107371fac3a891852701017e1fa859505c613a4287805f0796147c20684b90f4a3e2c1078f7f01c20574550852505c6230c453872c80bf0b8c1fa839b0a4a017c51b439b8b2a28cc1fa8beb231a0384335820f0ec23e2c3bf87a5073513a61718620877716541dd8a2d07b21cd45c043bb8b2a0eec27487fd0a4a2102254c0f1095121064388b748ffb26ec3e789370ff72fac07b82d581e20b521ddc5a50e1e10ac1fa8595145e15ec9b08cd70b56013c07080e30fd61fec02785950af616ac3f581a703461d441dd811d1f510eee2bd85ab0fd61d443fe88b707751ff62bd85ab251a1faa3fdcbeb0ff612e476647fb9f1e22cc38ccfaf0e311fb62928a448fab014421585ff081e182455385a50e671c3c1718ea68c1327ac435857b07b22a0439a91ff0d6a152c82645c580a22a22207c5c50b2a1824399809f182e0e744e689db137a30fc17187f30f5a103c1ba83971365192e2cf927e8c1317142d286090e1e1f54325916f0b963b8c3fe8af311ca2e8a325c3f50b2a192c5e089da8c970c641fa859505c61fb44e8864b15d51f562ca87d5159d1fb62ba84e320461fcc1e487ad1091182630489370f7b052c391d275018202dc183886500fa0e440ea45c592361c8c60b8a8905c60fb44c385c515391cce60b87328c130f8c0d3903d0b1a182400e8ba70ad91cce04f81a68e471c8c17182df14b91c8e54382e114a917fe2d2896f00ae17fa30ec15d02620dac332442b81e62bfa0b5c1310f7902861f985950af216ac9b08cd70fd605ac3a8871901422dc2211c3e1119e0ba20c1c14b24ea060c45042d58856008210fc38f05aa107a079c0f30c3a0144534821f0b2a46ec2e7842314220f644314423871e052c9eb88a1016e0304432421f8c3a087c028842314d118760288a690b2a23ac399805101e629a42ca85790b561fac7c787230c3a305c49744d1809e13440fa47bd871e08340ae88a08e2702548ac40f381e62bfa357c643003903ce02880f3134614c41ce893d0f220f6c508857b14d216549e085ab0fd633c458344238b2a2ac41eb88628833058c2988418843f015c7c185ce81e7014410f88ed01e61abc38984230e26279c8a78a648e270f8c81e813118821c4c532889b0af20f34378c6b5102e1cd43e9926081e7298c4cc80f30a620ce43f587d11f1e1bc4391ca0923fa2c2a378c3e3207a04c458586b509a9108e2ca80d1079a108a357c97d133a165432ac3cd0e69187653185950c39193e1e482e50aea429219dc9f505ca283a10fc051043e0cec02b85a50e12057a19dcc410676169486e870902be3b5c65d8ea70a86242c31a85950d421a8c30e865710e611f45f5859f03ca03842628cd70ae615c2310c57927d918765858aa90e690cee1ce88ee843f18742d28bf9043e015c19d421f89b6087a30ec5a50bff24ec83b40f3933200cc584405181e62fcc02840f381e6251217fc6af05fd0146079805116610e962d183df0f920e9490540f381e60b2c079805123b2255a2d0c6cb129d13a62928a28843b2b0c5aa40f380a203cc10e8bf313820e7404f8a2e843b03cc0288957043a23ea007c24f001d08761ce821d00ae1c944b7857906de1fb452387230d6a1bc47c18a24843b0e741ed821d0b2625bc1278908843b0fec10e848d845a281a127c58d228213a4101422d9012291a079c0f300a208b45f989c0845b01440798bf3229e2e0a0cbc39d11f505f609c896c81e723ec8a7896c80a301440798afe80f30dd41274051832e0b2c079819700a201e40be405181e601440bec39d135d05de07d85a317ea2b5c1d3817702fa0c1c37781c104590c462a98c61105a050c2ac848c859703ec9ad420781964a5203cc079143d014602883cb0af603cc4d78b4f06de3fe42ff40518b420f2c0798197040e03ec3638beb21e619ac0288ac10196035c84988f481af46b406b40f3832e03cc18888ed05964d742e743118efa0c422e7c6d5004e2c1c3658b1c8623027c1888a1088471cd450543119346453c58d42cd91321faa10fc21f0a3a1ef210fc99d0a22267a079c0f3032d0736045811a81e7073416580f3043e0b3418887b3140d0c460e682cb01e6087c1668a2526ba292c36586d506ea0b7c3fd42db8a36149452042d5812a0a3a166d35d0daa009c1668bbf05aa15ec1f682db0b26146c96081bf837e1faa16dcb6b06ea23da16acaf50d962b2a166cba50d962d8a165d2b5070a05fc2118620843f1df40e6420585be14120e6c21f039a0f84102839d0596273c4bd88db13c50b2e0f78654840b087c30e81cd880a169438481cd013e0f341668205140d087e10f82db058615e41ce897b034e277445a92c08587032c84e421f880a))) (q (q (ReplayFast.packedGroup 6 0x56c1f6824682b7056c1ce81bf1502164c173872513d506fe52a83d70b261cd4540415b8af2199a041c13107ea164c26d866702c6151c36e815b06d61b248cb9095202d017e019806500be020c10f896e810701440328083037e0a342ca85791d1616ac3f58f8f0fca3e6a146c0650106292a0dfc9ef1306240c1738a9a8107017c032896f0f220e744ee40338856014402f80650b4a020c019816b871e4602097c2c70e4d00ce551859507b604bc243803313b612dc32384ff12ee123c4e8412f954604bc2bc8bf901960fd474591c4810710ac028805f00ca2a8c1fa81e307b605ac24381bf071e172c1468af305064e94524814b24ea02ac041428d95ea12dc85541bf890e0a320b5c0510856017c0328aa3054e2e9457a83f50b2a06fc2bd896f02d64e6c2d542a780a210ac02f8065154604bc57a81bf0af60a9c1c089dd0f3e2daa153c3d507ea15ec2ca89dd0a6216ac9b093c10fd605745b5875107ee0bcc1af93df03ea188c87e8466837f25bc3c88a4a80cb017c0df848700ca0a9c10f848c89f71704503448d80a2123427d80571256015c2ca93a5058513ee02b892b08560144246848700ca49d4055805702960fd40f1838f07b60a0c27d408381060c3a27dcc5101070f5c326808289d318d423d448d890e019410f8057091a1fac7c78c44891b15dc9db936d0b550a9e02f81bf090e13ec03241bf80be0a9c1c781bf091a13a42e18595147e23c45d045c3926e0b6a283c119022e01f415e448d854e06fc24680570b2a2ba44048ba0891b45bc283848c8b8323c457845078b2a29b2246c0570b2a1232161c2c3120913ee1c785a5230105ae3f587510fd23e2c1ea816b03e913a649b814b24ea02dc060830710ca01f40ea42c3901223f2153c1bf054e069c02f84e90f2210ac1fa8875034e15e42ca8cd70b564d8407087eb02ba2fac7c782c309f6275c8fe897a89f716542bc85ab0fd61d449e083db091a0b9c7d487bb16cd13a62158875034e167c3c884e901c245d45f586c721261124081867d0c7e13ec4f1897b10a60eea27dc5790b4a4f0400185430e0a18dc7b58f571b023da42e1868d16dd13a61fa857919ad0a9e153805e85db054c88c42a7834e015c21583f50b2a167c23e82a70af20c6c9b08cd70b56057407087eb17d61b1c3a8800312da23ec1768c2727be24242c684fa85db18ec47d41bf80be014417681be89bf02243ad42ed85da2a641c7893707b612f47de841707660a3c044807d00420af492344bd8b4a1c148f6443f86aa0772176c2ed153110e621f84de85db45bc4f983d9046105060a089f0837f017c02881be854f4e9c2b74231922a08169db8734837f24644c49389034e1e444f94083902220643a4877b05da3ec4153405f810625bc102805f085601440df8231051a2a8c25e84390cae233433544bd982e10e625e8af4851b00cc4ee423181062e120dfc083040a01445498b770b2a0f3439a8b9a825f0e744e640838b8a08c42158205034e017c21c86ad09d22fe42bb83f5025e14b447c8083079615dc2ca86710a0e3e2c2d6820f1efe3234070815d0f4e088c9e68b5c825f16541fa81bf0b55020e1c282f307c224dc11b80950b821754041812f051913a60d386090bee0fd42ca871309d21d82389c52d0a4a28cc5df8ad88bef16542bb85ab0fe61eb42a887eb0ea20fd466b80e1140e1c4c2fb46ad834e1ab40d389370f7a18262bb83cd0c1212f49b24609859e429221cc5c5046210ac10284390856182444483e10af20f341fa85950b560b243f58639147d18262bc83cd1112429416f8ae88873069c0a583f50b2a24dc1e685790872171c93a850f060e0b2403e818506d60752268c3d90b2a335c9b085ab1ff21342118c20508561714304857907ea16540d387190462143c3e78525145219c47c5820f187a0832118c3f50b2a078c0d18cd726c216ac3f58751145e0f64118871b09a11c665ba88f1144d18260d386090d5b305c5fc46098296165449b87230bff248440489508b8b014421582050bfe1712283c3e1079a1fac3f985070d5917fe2ff8a99076e1822211cb5706d6108a304ca9f046227ca2ffc1a7126e1ef402b890b202a1e9c284cf8f0a1108c68fe88170fa61ad41ec8577240e1cd2102c231040a18242ff466b8a5a2e5232bc3f50b2a18845e782df06d6292c2118af48c1315e49cd85950b5620bc3f545ff84622e12266cfb50d411226920801c8463081402f842b00a213342448231126e18241fa85950bfe13a410780e117d623822ffc57907ea165485b85ab05be1fac503928d15e108c62d287090af221d42d28231112512268b7811d10ea1222274c3cd07ea16547c58728899b10ac1028595099a45bc274850592462e0a274c7eb1f1e2e0c8fe8a2e899b15e41fa85a50e1226ec66b80e117d6224a102c05f08560144102440f81964c2c06b42c381ae2fe2102c20512de2a0c16183ed153615d428242c385be0b0c52d42db812a203a102c40f07da15e427482db126e182410285ff05be3c0c9b687fb14660cfc26688f28c132fe43fd80d6840b15e420783ed0c1210dc1028a5e8c130fb485b82df14bd17fe2928a5885b713a420783ed05b513a68b789810912047608e801d0dea15b432b81e4891311f42cf858d07c6079c2d290dd040615c43ba8709098a3b5c0f284290a85) (ReplayFast.packedGroup 6 0x3e3c3d693af0aa204c40ec84fe851707bc180809100be164c27d41d9871e0762118c231060202440288918846315ec180809100be164c26d80f302b60fd414582f3070a08c44b48c0926c21fac3f9815d0ea21eb49d78551026217fc1ed87a2846307bc26d8231073e1fac946892685170fd42bd84db12d230249b087eb02de3e3c8fe894a84cf146c23f421f87ea136c118936102de247a077c39105e60944168919b047a0084077828b17c904161f18391020a01648ae41418fd63e3c1878a98812302440ad82671f4615542ac926302b60244133814b1fbe087c20281410432169438785cb1dc60a9c0c183911d6a3a9c9b384d714a50a9e0ad814b1fbe1e9c3d58f8f0f8a0a9c2e3850f0a7216bc51e84b718850a9e2bc939d27064e2a133c2190282087c9b682670af24edc2d54267880a14243f5410587220f8c17982d1020a466c84c8020843f050410c815b24e6087a0afc1df03aa143c9c7414182b602440a0815f252e3e8a0a0c57904ce0fbc0ad8091113e0e440a0814b0b4a25a438493611dae057429e809b03a9099e44f814112de16549bf85ab0fd23e2c3ed8ce702b60e445ad8467170505062bc834102be0a9c13385950b564aa407087eb1f1e056c0a083c90cee45d436f830f1291099e0ad809120ba227c1db889f0b4a1c240af82670f9d0ede2ca85ab0fd63e3c27f435f977a2b1a0afc34102bd060e1c281828683143c0ad809102961db4470415f854e057c1af857906810d7e2ca85790b561fac7c78c2917110d061f783c90b2a4aa49b090a5059203840ae82e504590a9e2ca815f054e2b5219ac595054f195457842318a361aaa0dfc3ef11c225b404b834106ea340c0df42239496088c51a422d86ea0a9c5b7414187fa123a068c5750a4a0fbc1e485950b56429495482c926c21fcc17280e106d605743d692f7279a2dba048c2190122297c0488a07012220845784091843202444f9809101a208640a0822d04622a7c9d28d490fd6138c54c8591052b11f4931423182b649cc0488219043d08b61ea8091043208c20a0c21901a2024448c93a50282240c5538a99083a2a3c25c8907086d05062bc85ab1fee050210fd2a5043d0246068857902b6024493983d70b2a08b439a8a28845b16542d587eb1f1e0f5c37f91670fd23e2c0f183ef214a4aa45e78f7f052a03840ae8749054e0cd41af409181a2056c939857907aa16542d587eb0ea23e3c37f90fb012103460688219076d03460688595045903461ea815b274a14940af870109a223841f785950a1e025c1a0836b01a21bb47cd44d196ea1ff49bf448f84a234d223fc5950b561fac0f183d90e6a1c6c268446785e6223427c8c22873f302442e8a0086bf1ad4510421f9502202452a4141843e47f40a043398e123cda18dc219123106fe2928b6682bf49cc0ad410583da04120adc3390602020c2d2815b0c3e1c2430f90dd1a15056e1af841906720f841808083050a056c18d815f242e069c2bc8903037e257c32189c1079a1bfc40d87c5063216aa0dfc35f06720c04041815f02b60a141f09217034e240c18d8419131211fc4e0839f037e1c544bb439f883226da18dc3390602020c1af841907c20a141cf921706350d7e19c80570602020c2d2846721ba0d7c7d685a50a7e0c64652435f86722fe420c835e88cf0ce45fc84190602020c30f835e88330e7419c830101060a1420c865b0ead106619c83e10602020c142815b0b4a1c14912848f08ce2fe402b90dd083232ec0da44678602020c19c84670739123e2d283010106056c19c839d0e0a48941f08285091e2fe42c990dd197606d454489591781123e18080830672119e14280cb1f750ce619c81a702b60e74481846686730ce40ad89890b2a119e4cb880913ad0ce6298848f0b2a2f6424783390fd63e3c2bc846709ff2b549ee8b82891f056c233848f22da04c427f83cd0af22a7c378848c89ff056c54444f982ba26a2233c5311f06119c2bc93c10b2a2d9c4048aca88cf119c3c8815b1231123654f927114bd119e298848d0b2a15e42d587eb1f1e0f6c23382f3070230ac27d9271148d119e2ca85792782119c1738b6688cf16542bc85ab0fd63e3c9e08a210d6a119a247c15b0c1912360ad84f888ff0fbc1f989b082bf057c1ce831b834e0afe1af89dc82bf057c9da82be82bf2c0418d8301010610740af40bb851603bc23f80bb0151119e2bc93c122ce27e220ec0fd17d510660cd90b506bd0c6e18d82bf8b4a0e7c386830101060afc76b8543089e1064233841d1d25119e2d2839f0e1a057c180808305a6463220ed0bb0e7e3afa20cc5a50a860e7c3868beb02bd0e7e180808307f20f6c580841c86df1e5c3f5428d88aa3d4210dc0f9080248a40c8818b04360af4146435f89b61b5483f8026858f389c0d88db6854f0e0c97b428d851644ba0adc3010432020e0ad8f830106017c26d80510336262426d85a50a7e0c64720816f136d091e673816f1f161fa490692c10a8e169c1cf408380be056c21580510105087e54e8c2914b1020e28e821f0cce091c1fb80830aea15ec2b99141148d091e10f86670aea10645b3421f873a14742bc836f0fd61f442c9860d153e1cd426983d70262358452f41bf87c20f34673816f12f61d7431c889682b7017c0ad81bf0b260f345ef41bf9382056e02f842b00a2)) (q (ReplayFast.packedGroup 6 0x83c7c587a501a20f2496f837b1201011e00484d10b2a03841f7820f1f161e9404880fd008e034697989f6808f154450840098012255c004892b037e002409e80d10b2a03942bd8091128a011c2d68091128a0fbc0ec89671da20b3c2e88d03057507661f78fbf12cd04f606880e5001206fc0488945027a0b3c33b8413254625bc2cb894e827b0fbc09e41bf81a20394004892b012225141f7897305ca04f619f813f12d90346072800901a10396004890881a3057c027c091121e092c48a400980122e0c292800911d202440af848c80130e6c1a1800901a20394027813581222b02072c0d103ea092c0ec80e5037e2e845df8b1a81cb076412583cb07de16540f181bf1636154416f87a50f4e414419f8f8b03e23dfc10780ad01ca04d409e84870cfe236438f800b0f9a0cbc25d81f70a3243fa0dfc3cb037d07de1e582ef051507d60688091169614940ecc3cb0af60fbc2ca8b5726c216ac1b5815d0fd61d440fa81310cc906be2ca886e81a3291c2ca892306be011e1f7888080130d0c2ca839b001215e406881af03b2011c5738aef25d61d3c3a88f8b0fd63dfc42e842102ba2bcc5508adc808f0f2c2ca81f715c2225461f84b70fd21fac9b7851f1f161d440238f7e83ef0fbc2ca92eb027e1d3c3a8833f1f161e9c3f582e31efe221c61f8aab02ba1ce456241d987360d0c004857901a206bc1f781d903ee2e7c1bd85d083ef03442bc824b035d07660d783cb07de45f41d082e50f4e414419f8751097204fc0fb8b8b0156179a0d7c3cb0b2a02440d78ab7157e088c61f41af8b2a02441db85ab0b5a06bc2928b48835f45f41d084b90f4a2cec5998f8b0a223dfc6168b3c81a315e42ca80d1078e07644ff8a05187e12dc3f487f3279e3e2c3d68f7f110e06ba0ecc57901a210dc21c87ed0af216542d6917d187e1e9451c8a311f16362455040d18122287450a835b13ed00261a1839b01a20fa4004804f84962bc2004c1a3068603441cd81d907d200240278bb4808f07d402381f6809f0d0c45380d0801315ec24383ef0b2a4bac09f85110a461d3c3a8833f1f161e9c3f582df05ca3dfc10788870b5a013c25d87c70e761d1c00443e983b202441f48ab90a22148c55d8beb15690fa60488b4b03b20fbc04885110a460fa4172833f08762fac5a743e98a4614440488b3717d62d321dbc3cb0af6088e3f487eb0fe63e2c3a887ad1efe07d430e92de83b30f2c2bd83ef0b2a2d5c9b085ab06d605743f58751224607d2068c343076e034450085110a46280c5f589fc81a3291c1a183b707d20f1c1f785110a4603440ec840d0f4a3e2c7bf815d044510e61f787e90fe63e2c3d68f7f110e4b140d7c15d035d0fa60488a170a22148c50c8beb14250ede0af8439076d0d0e0af83e906850e6e287815f0122123c287839b07d21654233850f07360fa43b483ef0b2a0f1c43744d182be27ca1cdc50f02be0d0c2ca835f0af60e6a247c8e9091b4a942d587eb0ea2239a233c57b0b561fac1cfc751073d10e63b4843787de16541e390a50b564d8416487f302ba0db43d681ae87d3057c4f9824b153d0e6e1cd85aa876f024450e8a1713ee193c4f4439fa30a20f21afc091143d0d0e0488a72835f076439c81af16dd0d060858050860b0a0c0f0830485872fcc517428b86da22f20bbc34116bd057e0af896d02be05dc1af815f12de086402891e90a220a2c4a7417782be0864202805123d224f41679345129d057e0bb815e84974bac3a887eb0a4a24a419e415f8496057c4b6424b82be092c1a1809105861d443f5885d12de0d7e62389568687092c0af821900a204fc2028be1059e0cfa161d2eb1289092e0af890882ff0fb4508415fa6b2057c10c817f17e601443be8b8315e22d9c5d083eb06da17420bfc21900a2057c97587510f4e1fac3be82c310ba01442ba824b06863e640bf85910b56143c43b424ba5720144443824a8687221c58185511591057e5f9821926ba4d640af8a4a8683146c14542c397e60b0c19dd35d17090b0e0488b7b15aa1bec59842a78d9628920afc15f15ae05745038a25145e28441b683490f5e1e92145c37107d108c61b8923e843b0bbc10e40f59496289435d83710d9603d210fc5110c1508761b8878283b30d0c19d415f8432014207ac80722cd03ce05d850701ea02ce15e925b00410246180809100a2056c02f8593046202cc079916f0af2136c9ce85ab0fd63e3c622843881e727b440489e481670c04048805f0af2146c0af80b30602024407983f50462017c2c9815b0b564d843f587f302de3e3c3d681d902963f7c0c1821d0aa20d7a0ecc1d90aa213fa0ecca01177a27ea0afc3010122017c26d89690602056c04880f300be02cc10f838505e608c42c982c30bfe31c4359884e81670c04048805f0a3602cc180815b0af2024407983f50462017c2c984db0b4a16ac9b087eb02ba05bc3e881d90262052c8dd84d3144102ce18085790122017c05984db12d102ce180815b071e024407983f50462017c2c984db0b4a335c9b080e1058605740a58fa31002057c059853c843f087c2ba82471295087e1fa859326c216ac10f816f0fe62c8c4a342318602024402f84db00a208c49ce8c090fd63e3c24642318602024402f851b05160c0404880f307ea08c42bd805f09b6056c2d28c0926c21fac3f9815d0ea2) (q (ReplayFast.packedGroup 6 0x1ecc00341778e3a001c06b87b304b605dc215813d0af6068c29682cd07ea11fa166c007153229cc259838f059a16ba0bbc13d0af614b40bb85950b563f643f5425b84b6001c3d9813d0af6068c296828f01a211fa147ca73051e164c02f425b800e035c3d9813d0af614b412d859501a216ac66b87eb01c20e7a12dc52d15122a64374825a851f2a2453988730845096e43992f282ef001c9d187b3027a15ec0bb413d800e0cd409e422387da08469798fa5250904f61088007012e046c065813d147d05fe1478fbc827b001c09e8211012e046c06180cb220618d40bf93a304b6474c111417f800e1ecc10880972206038438e811b018602e418883430aee28bc0bf89f325520cfc50f417f82fe240c1e3837b26d627ca12ec391028a300a108ca35000e04f42078a3f000e1c743d985770966284451989f307ea16542d487e91f1602549ad929501c202ac9b78211145e05741c981d50262097452343638d5213221afc11102860d6e0fa87f6827b12f409e4343898e17ea19fc51b00bd04f609e8007066b031c1f281fd028620b404a81f506c504f65178a51067e216c00389f30efa03ec9ac935d0fc60cd406184b70bce04f219fca51067e0d0c2ca87548687287c19f834308560d0c02f82e3148e14443104343800e28fc0659120867f001c09a89f286234c2c0408150827b001c09a83110ebe0cd42bb8a4b0b2628d428c85a90fe61eb409e4335800e0c4451f40858afe0212197c3fd22510c1e2bf84d285ff15fc91f410582960412007c3df001d0ba69da89c481a30fbc068406589b60192127c3df049d0a2e07b864a84b3165497e423188562bf210fc291000d08160d1841881070c04041405f8602017a096c12d05fd07d605c8736835f068c1ce415f87a609620a0c59f111504f651783c71422289417181f4826b1d7c0284071894639e2003c00715e2001c0388595027a04d203bc3d1028101c60d7800780e225b40af8091000e19a403b82050a721afa102c3d70fe229ca03bc07112de164c404400780e21494003820502be024448c89450b2a087c7688076843f0f7c0f380030b1a08040988603043e11f42608f1b12dd0816038815f12120f5410241418aea04fc0df40c1818237dc14f8dee81833bdc6a58f1e80e3001c038850f0182025c881811b0726050210ac43f03bd050604b843f1e2503064708070816f025c29c91030236028c060886503ae11e422384350c6211ea038c00702820f7c038915f00624a541d886ef060e02dc23c8865250506fe2ca836f0b5505060df8141079e16542bc86b70e421bf20a0c1bf0b2a02441eb8140837f025400383930af201c40af809114e60f3c0df818703aa04c44f992851036104487081f8837f15e40af89f302ef2a7c53d813f0461050639a8b4a81eb092c5da407180e215dc17480710aee121c0af8903028216aa038c00702be0244038879126f22d0c54c8ba502ee07dc5b1407182be02442bc821500e2092c20d81bf153501c65238a4b0122057c003821501ea0e2451f821f02620254038929481eb15e407a4215943e0f5410a828b16950856537859504290a2e2c9873480e301c40ea413d87a61cd2003c00715aa001c289813c837f1654280413d800e057c0488579027a19a432e8ed3037e14e414582e98b2a0ba2145c28b14f906fe003813d0af2057c0df82e9904616aa15dcf8f061d04f6003813d02be024453f8b2916ea16541e7873485170c3c40c87bf10361f14326828b0966409c2ca8a808447454434e41f78d720dc43cc41f18d724cda0dfc5930b2a2a0a003c1bf000e0cd20dfc007035f057c52f4007837e088c2bb80070122251438081ae837f001c0df4009830e3e72003c2230012001c0f883c907de16541bd92df0f4a3e2c10780e126b507c62ca81f711ca050c0a4842b062a4d6a003c009044607c426d815f03460244539830f11ca206c40e87c50f5a221c1748669012a001c5328a7501fa1ce2003c6b5057639146d980010e5e001a174c17b030e061453083070f810aee25988a2851712cc2bb84210a9a122a12ec5770966148c12e87eb0b5215342a5867a84bb1e843e88bc8844702440af813d153216541e4885b0e6a2cea0fbc3ef061e07dc40d850f0f8a0ba210ac7351689082e1b592f6835f0f241f781ae83eb0fac20441f183e2057c04881f5123107de187864d102232147c5836b04b907c604885a503e21c2433488331dd107c6048815f027a07c448183c90b4a15e4384851b0b4a07dc10a8ed683ef0fbc2d292a926c20b24070815d06d6440c3c541f1920615e49ce85ab0fd63e3c187937710ce29aa09ec09102be04f495285050fd63e3c45641d99f162fec5f5413d83b204f404883ef041620743d681f083eb25bc4b6885d0fe61eb41f781f1a5e625120f1cd9510b9076609e81bf82be246209ec0470011021635d921520961362023c91307563f7c0a1933f0192491c3ee808509110026023800901222cc4072c24b170503461fa8b0e809f0b440794047945e0026023804f0b2a002407083ef041e3e2c3d280d101224bcc48e4047809e011c2ca800901c20fbc1078f8b05b1013e0af80d1009e011a068c0090686165407083ef041e3e2c3d280fd01a24bcc7c587e90b2a02444918ab881a30fbc2a892f30855011e00480e10122011c268859507de) (ReplayFast.packedGroup 6 0x275c4ee807724962622041c00711b9010e0038a47114a078c028897a801f22140f989d6800f020c0078007040a06bc00a80430a3a149c2978b45083a2cd2021c007035e020c00a8579008604d40418143000e08140078ab3017e0054539859507de4aa49b082c9019e03840ae820a819f02fc0078007040a068c53988af0b2a2f3a05fc0830286003c00382051661020e0078007040a251202fc47d1e35003e00a8007035e003c085805e801f001c0078379035e020c5da87250af2178c5784083914a001a02bc1e70cee015a021c197000d003e0218143083625bc007805f800e22943c48a9e8087001c4528b82800f001c019815b135e050c0198015025e27044ee885b27d62622003c8fb002a020c00392731289001e00a800700860a141f2805103ce25144ab805f0296213c1de80591ab9017e00a8945123206d4123894e80af167c8ba8109017d0146003803317f1005600a805702dd005600a805700be033c028401580ae017c00a89a2817f444c2c6847d0ada235c2248571017e1314176400f988e003a02bc16b00be014402b88a525c2291a0b5c05f00ae06bc1d2805f00a2015c45282231705015e0b5805712f6017c12d805082d7017c0288083800e00cc0e0405780be014402b81c513ae078c90a89dd103a003c3d689c10aa21c944cb405780be014407a8057083625ba02fc08300be00cc1164083810610ac02f80331346033e4528b1a8107017c0198083019e099c2ca82e70b2a30cc5a540cf80be07641fa8033010605ac12e857901ea050c885801d0c86033c598824b158105ae1fa803312f600cc0a189c10af205ac07a424b85be1ec20ecc05f0066020c12a826701ea00cc2ca82e70af2199c1fa824b11b22d2c5da83bb0cf24ed40ec874e84cf00cc4d7825ba626275a12ac3f500be00cc041825504b6097650f88a5148d096e07a8143003a190c06785791662139c5a940cf8af222940678b8284ab15e41fa80f5006625ec4f18143003a270432184e684972d3c5d7831900ed08b604188de843f229454f405f80be24620cbc725035d05fe94289ae82df0cfc508405f82de237449e8909060208140bf805e82df05bc4b681c5010623ec452894482df015c4b78579032e25b449e800703c6217428883f507ca25143f5936102963e3c0b7894f26f22f4412a895683db07b4086417f87ea05fa00ac015000d07163928006834f049c0ab4057834e015c00341c188362fe20a4cfc9004d050e3c880f4802b07040a1866d0292005442241c1905a07141d883e503fa209410041498b4605240a1866d020e0702109c2a71495083e07e8412841b0ea481a41f38986146c19e41778aaa080a072c30117e6039209ec0f90425039609e84db0066039209ec13d083605dc07a81f30f2214742c985790b561fa47c58205166208145ff8a7283e704f420d8593040a287c0ddc2e7169505de07a841b068104f6019815b027a26ba0b5d10b132e0b7c35787b0827b00cc097413581f2231207ac03301ea165409a81a7035e056c4d583d30f3904d6019815b035e26bc01981af025f078c4eb40f5806606bc4c48033034e06bc9ac82be81cb16949ac870d072a137483f8f4680cb03943fd403380661fbc03240d180360972032c033000e0344215806501ea017c5a781f501ca0c4207ac3f5027a15ec28d8cd701c2440a032c0d1000e04d403281770b4a05ac53940d1800e01949d18177006604f42bd80d101ea07d4188930b0022032c1a18ba51772173c25b83f5025d03d60688065000e00cc0fa8bf306222a8c072c0110685034609e800700ca4e8c068824b048e2d9a068c00700ca4e8c09e8bf314f6087454f406582ee04f410f806501ca10ac068805f166216545a988ab01e90346068813d034605fa072c0e500c905de0198097027a15ec0bb85950236046405580e1037610ac1fa820f0eba1d445b8417f8af6099a072c0d1027a00cc04b80e506f61bca0bbc033000e025c09e8065023602ac0bb813502fe29ca0bbc57b0375019609e800702ee04d42158a8914e6017c28d859300c905de003813d04961ecc54f40f585c61cb2032c3ed084500ce09e803300ca05dc93980f482ef001c032875f006604f45b98a8f07de02543a286f306ea2d72032c033027a001c03293a316ba2fcc547824700be03d61668b3881431a4c76e406584b600ce0bb80070b4a00cc0ba8177000e00cc3af813d043e14b403284b901ea16bc3f587f30ea21eb40f9820d27ea22ec050420d8af62d6c1f793811f024bcc05581310cbe2c9a0f9c0330e8a001a07ac0070ebe04f454485af0fe61eb49fa874514f501962bd8b89154e4aa42ca83ef26c203845ab815d06f608b45a94033827a05dc147800727460cec19f852d0af603d425c85af0fd21fac7c58751006616541fa8727041a03840ae8095022202ac0f9813107260752019ca7b06de29cc01980650c010dbe07f8a9e81eb04f45538b6f048e017c07a8b52867f10ac1258b1a86772fcc147c177027a001c0d1852d06760a3c5878b8911760eec544428f8af621cc19f847f051d0cfe4398210867716943868007026a0cfc20d833a867f14b476b8007026a0dec6258eb482ef1c740bb813d067e2a3c2ca83d90e6a2e4a19fcbf302ee096e09e857b0346096c5b98a8f10e6216c23f833f16710b361258b9284b7))))) (q (q (q (ReplayFast.packedGroup 6 0x113c13041418722050404a8393040220b406383e506be07f2115c3210d021a2c3498f748447088c323823a838f1c243514141828206140e3817b02a1050604a859f040e046c08c82fd0186031c07e80f702a2004c26383e903a24a0c017858f077a21b40a084810942421c115869d04de0ea2115c659055e08ac13c43e9812a046407b82fd02a2131c009811b018e081c0eb937107d2112430843d58006235a17ec095040e07d408d81190186031c07b8021002624dc1ea90f507d24a0c1d482fd07261c3c9a983bb1dd10fa626381d10b1e22a21d4c4c7250626941d482b487ab025408d80c303ea046407b8021068603f410388b9055e0e2c8068f0904f10f464c88432800f001c53343cf800e4c5a00cc00700310f1e003880a8777001c99143b7800e4d5a1d8c00726690e860038af6873f001c9814303800e0c0a1cec00723a90e6e0038d5086e3001c695436f800e264a1b0c00712990d1e00389388683001c556433f800e268219ec00711c50cee00384be865f001c582431b800e288a18cc00716490c5e0038b608627001c5ac430b800e2db2183c00717390bee00389d285ef001c5b242ed800e2c62173c007176d0b460038a94859f001c54242cd800e26fa164c00716f10b1e0038abc8587001c59f42c1800e26b215fc007165d0a9e00389b48547001c4f0428f800e277a13bc00712f109b60038ae484cf001c568425d800e2bb212dc007145509560038a3a8497001c50d4247800e290a11dc007162508b60038a0c8447001c58f4211800e2c320d7c007149905ce0038bb08293001c5524109800e2eea04ec0071751024e0038ada80ab05240d7402580aa4c7443c8093004a09b415b85f5220900960498251263a015443c822307ba08b4156826f0e0e3b746db8ecd1bd23a9c7498ee30bc200943034093813a09440848239012609d2084c25100aa4c7443c82230752425c04e83e507ba0a147dd887f0212084415b870704e2091c00380190d820b1c75a410987fa09441d48361212e0f941ee82851f7609f413b809b01320ab411d86c10db21c1c75a8edd1d4e3ba47718e270d1e0c2c4a1409d80aa21e40b9887f04a20a14084887b036e0b4404e824b200e09e20b9c87f263a129402a887904460f741288239056e44142f5870702e508b611682b684974c7430989a70c6d091e16881b682e73b747668ebf08a63a0c76e8de91d4e3a4c0b98ecc844b36dc0d28e2680ab0ff412383e5050a079c3fc931d044a17d402a424790fe03f443f803d20f108b688285eb04f1088e142932b1f99087e350869f090218ca10dd06903f106ee29a81ba842317ac88240eb8dea1bdc075420b8796101c8d741ab87c20e4498783170baa18b417b81aa840b001c5b6837116a108060e2808283ef184c19741f38b1241ea0f8c0071aa24bd20f1c007149d07160e281e3000e2edc525837b1f8e20743d69043102e1e3c551920f16d61b145d741e3838a078c7e388170fa620dc0f8815a811302240a841f183c63f1c40b87d3106e20743d6881103c207c48f7920f0f2a0dec1e38b1b16ce194440986cb058107c61bd81e31f8e20743d69043102e1f4c41b8a9e83c7291c2bf8515177a205c3e981f0838b07145a741d9a52a4d6c05580e116e2436467d41c5943e161c1e58b4b0d6a130c28a904d23fd05460a8811a8383001c9a18b50837f1adc18941bb8b3249320dac1b5117e316479c86e71eed06d635986e118b23d9c3768f3a835f3b4c76c86e3004d065e0038b9682ff1adc5a541058086486c4b740bf800e19a499187091dd101460038a768087010c10c80512516010c08280be826b145409a927082df1c1c936405180a2251205ac57f27410146028883500850146021831b016a01441f7837b068e24345b340b5816a0146028837b071611aa028c16f002a010c1fe858b17060144098820107560944919416f8e0e4ce20b5c0070545056e0038bb28287001c57c4043802a4a2c0218944827b145409ad04b060d02fe05f80f8825f001c5a840f9800e25aa07ac00716fd03960038b46819f001c4a040bf800e245c3a1894c808725b4021857f0b16485440b87d32062143c0f840b589b602d2021c0070086136c8f482a2808700542c5804310e60dec202896d00a23d2409888c1059d010e4ab80bf2422010a05fc083000e136c9bc82a28123001c8a44083800e2e1a03bc6490c8e2b32021c93d008601dc8fb813100a225b203bc04312a215fc4aa858b1fda014440c81310ef63f4410080ab07ca24ec49082830fcd014626185150c05010e0038953122e25ac0fb9379129900ce0038b20802b001c4b8400f81fa167c145847d1086045a003c00f02b6014400a809107c2001c7ee87eb00863022003c00f02b600cc0038908801f003c0418077002a02fc07c80f5019e2d3c10d80c5181d033e01989af278e2d2a05fc077010600cc00789af14e616540dd4077801e001c50f400f80ee21d40074077801e010e28d8050801f010c0418015001e15ec03b86790ea21fac2d585911a82087a007c0430106001c4f982c3000e003c51283eb042101de0418043006600544c480e527d62772021c595001e020c0198007008615ec1e881bf0b5604dc3f58f8f02fd010e4bd82fb1449003e02183d10af6020c07a8033002a003c03b8137037e04f410f40778066) (ReplayFast.packedGroup 6 0x28d45ca81f5241e0e245478231173225849d1814115be2c447d78649274a0fd44088c6b171a3e2c05585892232040c67d4231a036065a0eccb73032e2e540c78a3503ea483c54783ef03b225820c7c1f5031e1d945b9418f972a065c2c5823113923e8c1c5818f167108c60cb86db151e1dcc59c8569172508be9ac81f4845b08541f7890d172508561bf819c842306a400c40c3818609dc160813f05f5030e1e780c30495082e8d6927883eb1af45ca86cb16b9076e16392e106dd07360098014838b05743a941bd8e0620a20d9c6b716a506be12d82c9274a099a0c9c3cd07ae099a0c8c3750691007e00f816a831f0dec235414b870a052a0c5ce2d0d1a38ba085c10b003106063418e9882e7084411982150476370a0acc3930d0d02ee05d8c75057a0734010414f9c7e069470d414d8b9a4fe20a0c3f9070e105c1d5887a821705540cf40978a764c2c04b815f0231028676680a11d4d041e2c4847d1a7d04065a98137031d03ee44890631c71030e09c80e481530bbc3bb401f802a0d2c080801517e6020c07d8193003e030c054810704ee0a9c1b682ef247a0bea083c7110636211c1234101802a2fcc04180fb03260e7a054c24b06320b041b983eb0c5e039200fc0150152005400f80c30202041c19f8019041e0a3a083c01517e60504080801501f6064c5f98083073e053c00f8107029a042c0d9822c829b06bc3178172820f005407d819317e6020c1cf814f003e041c0d783a11789041e00a80fb022e0054080814f01f600cc20092910cee4aec1dc83ab271a4e7c6274101802a053c5f9808301f6064c061839f03c60a8c185814306e60b7c105815a8187030c29b935d0029030e0c088d3018503fe15f825b062603fc07a40c3a5660404083834325720f4440a40b9a03e10bc01b81da806315fc2c18306803f007c5f98219006205dc33f870b0f263ca43248142803f00c45f9867f043205dc1d085cb003d00c610c8bf304c206f401880b9010607141188018817300c413081bd1aca2fcc10c8013003208c416482bf04b617a41e98137103610440fc8ad7015603ec0fa824e806300c4054c1f501f62fd456b83b3031606440ac8bd50f1900c65f9821904c206f4041867f0e1602a405580b901862b5c1178371006231ac75382e3044502a633f826115ae0cb41f08123015200340a6886881531194054811100ba00820dec1bd018e03ec0fa8ad7049f04440458158837b31842aa80c70aa64d6407d81bc846319fc6b282550462088c32382e3049d09561e68d65045a095412582e307da191c1bc923a84c3032c2f242318b0e0f3437f8c830462207409887ad1a5e1b0c19783831a6d08c62c383cd0dfe320c40e81370f5a34bc118424f9a7a0b0a121c2e10d6e3c9a11fcee309ca3ba211dc23308a6375a119c211042a11742288dc4842b118422f828c842308fc6e5846308b23d2a103c5570abd08161958432828f390c6d881a51c3d018670283e1018e07f40a3835b00c1044e279937a80c3018408941b38c5e0bb2030c3e103ea31840fe823300c2447a0d6c3ef040906a60d681a9034a06cc72041a99b5a06a46d04205879a0d42101c6d501223dea100c3850ffd07b62ac914283d3156489b40a9850e02e40548485057106ae1e58d84833b4a2c04f801880f301e436d8aa6831f2d4c09d8a4480f325cc5da935900f22dba0c2c4c702ad05de0bb826705c60d020bbc2e105ca08420b7c67f02dd05961e593d282070384081415f821e0852081c47d0b363f0c08184ac8253426c6314125a77243247e140f983d207b206cc6490c9a2eaa069c16302ca29e2067c00525c60efc1d680870c862f2c15a856e819b47ac37c40bd86660fec05e8c47049e006495c830b02b6211c7c2812e817b2fcc4b7804302524d0468d80bd031e0f7c1d285a301b206140fe40bd82522fcc4b7804307f60f7c05e819d019a05dc3ef40bd87f60f7c20b83fb22e20f7c1fd812901a602f45f9896f00861c9400c821906663df41aa8063228221142b98361068e049407c83f10502145c0af838d019d063e0948bf312de010c1fd83df033a1f2489f88050fbd062628a82fa81a7080c06985551d0904a61fd917117e625bc0218189031e3e845f9896f008606240c7882700320ccc0d593d7108a42cc09441c39d5e36c40d88e1e825314fc0cf8381025106ae0c78bf312de010c0c4882700320ccc08082330251034e0fe82030386034a0c2c3fb241609ac3ef41298a7e03a41dd87d8824b0fec1ef81e7024a482c3ef812904d60f142ad9140824b0fec1ef85550ac604948a0415182f60054077815082f70504151415186f604ba0a5c2f30086052c1f1896f22ba1a9c0c3836504c607520a0c37f010503462f785f50d45022636a8709012239ca018c255045a06bc6b2860e802705440448335040202540a080131986262c12186190c6e06ac08c803101a20d6a009c3e10f6602540a8814103ea440c0408311261603f40a2801305ea07541948325252605e418e82a90805022604a81f5028202240a881d5023203dc0a280be811307d4044415183ea05441028089830a21940bd8088840b081c0a8814107ba105c1d9880304c105461038141080a0f7420b83b32746024436a841f0e0a19fc11d8095023203dc0a880d1040908ee1488f0d1e5e0bac3c387cb0676)) (q (ReplayFast.packedGroup 6 0x3e3c67b85451f8905a607b81678b1619020a9d01f033d05160918166826f06cc711411f8d7a045e1358bb8812708ec6d5407780ee03645694045808a162404985b5022d024e02285890126006480e842d203e45dc49885f903520d5c02a41179d9a40748bb8edd045636da071d1c322ee046a049c0450a6e061c2c483850171011600a804501c6061c49b838505e615642258093197e03c426f8145004208042ea84f5074e465a049c0450896038c49b8093094a163c15e8740808b038c8dd8709030e011404985550aae143436786cd0b1e054c068878081c7038c7c1870881c70e0c80980ac808b0e0c3829013008a02b60bd92d6808b1c14809893701de0254009880f0089024e1c1858b1f06052c0bd82e90a860ce2022c117021100c67c180c72216307c01883cd21d21bfc3598643088a1c243c0402b83c604dc0b9800b002a161c1db830107960cc40f0833d0286052417382d904b23e2c67b8bff19c6022c0b68169070a316c01982df0aa20a0c0718f03035a1e9c3a486b301261a94131400b802a05cc1db830103c60f2c015880d05b2042400587a70aa2316c019402b826e050a005c1e10442161c19887511f1e3ea45b88f9b0dfe04c401580ad05420a5c35990fb005e39d43a48445023e1a94178800b008a40442fe80f1041104de09b8173a6b2005209bc1e3076e04dc00a80130b0e02d4609812e826f04dc0f141178742172c0bb8f28822b1e44063885e8187030c1dd81550cd2388a076c6690186055471940d58036004406a40bb8b12046408d8063057a166c23e81eb265d02d647d808b81160a8c05a8989003208644d180bb138204544cb82df07da0324062877112f626dc2c383750389022e05a8989022e046c0768173054602d44c480bb13820dd44db808b08e105ce05a8989054605cc4d7819d12f6161c10c89a3022a265c05d89c105be0fb40e2cfdb13ad05ce05a89890432268c05d89c1022a265c16f83ed06f605ca08ac0b51312098400c40b58176270415180b5132e23ec917897b003212c413387a713c634bc08a89a282e73d244eb40b5817627041f7817313c602d44eb417391f6275c05d89c107de05cc4d182df1a9905ce1518173003102ee05d89a311f60a8c2cd81c512f600641b487030b0e0a344f1429185060b84415428d80320a8c2cd924d0b12275c35a828f0156032c146428fa26a412408d40bb803211f4151859b0b1223ec92684eb01760f542a0428d854a265a08ac0190b1223ec065828d022a166c89a850b0d8d0a3607e88fa850f0e9c87b42818cd206d2021c04312dd09de8d6827e84d71b2c5b7424b84964164127413d8e1e3bca09cc1390279099e2c480cb0cb6446209ec13d23fd098e015856084b70b9c0a48033264a0a8a12ac625206106360c6903082b3166c254407180e20304116815880eb113c03a424f889e0cea000c44f0001092e227843c80af14a402b42498a66015a123c45f00ad08ee22d80568467115c02b423188aa015a117c45300ad08b622880568457118402b422788ba015a10dc62900ad085e23a901c8297060c0a5412b89fa04aa102c0eb049103e607c821683eb17bc11341d9850a0f741fc83c4838b00648f080c911f506e62df8204833f077c0cf8018835712d402b41819d3e060475040df84561a0406f8e9e83331a343478e9880fb01f47b74197801a00444348198831f17d4824417f8d6a05fa0c2c5a112dd05ce2cd829482b3356c0ac8deb053a37ea0acc29b053e3bd2082c2e90a8619a40aa83bb018638ca081c47b02e6015a05ec0d10865024e3bc87510435015e02b8b730126272405e8a350206309c5c94103820602f41da8a3482071d6440e8093017a270c51a409381263ef40498669068a3ba2049c0930e06065a049c0930e0a040c0fa85990a6e49345c64093817a28d49d28093020607d429b8b990c8e320c4b0813102b1024e0e680928207040c5c6810527462b7a082c0bd274a28d2081c1970b12486c08140bd831e16340d58791032e041405e81ab032e063c00190850a8216641fb83df0f9247dc2c681e708fa041c46b9253030a209c1c08932817b06ac05e8a8f031e06ac0cb81f50b32493429b850f16ba47dc09883f313922e4c35a857f06ee05843db81b90a9647243a5418f8356065c9088b99032e063c0e2867f12c248bc2e581d8831f2e340b7818f23c202ac8fb81c50cfe25845c9922f0d6a172c56f822d1dbe0f5c40c831f0ef6215493e422d861e1be435a8ad883b319a41a28ede838b191c5c641ab96e6015e4b081ab00ae2c445c983ed1a9906ae02b819716220fb416f83cd15be48bc51a92f5167204dc11b842516b9015e08181c507de065c02b8a350356162490d8bef139106ae0d58057146a4e945c64057838a065c02b8b8d0b0621444b0822d1671015e0ec8b9900ae040a0ecc1c507de06ac1728d4d172507160818a8f08024ac44e492b916ba12bc5c941ab8432258456f8a8f032e48bc51a800307de4bd459c83e10e2e0dac1ba832316b9063e2bf8583171504de1c18326824b04a488c812518c9040e08189c9172a063c51a813716e606ac547822f12c104de0c78a35172a040c4e4852103b22ce409b837d038a2a3c0b18752838b040c4e481d916720df40c78a35026e2e542908197038a4f2a0eccf8303e9040e0ec8197031e) (ReplayFast.packedGroup 6 0xb22018c013002a00c41378051180a4962028c143006200240848649008e3b8a018c5eb001200c433186610c7a4a1c0284031801200c40ba801c80630a1443d801480270054018827500b200bc0098061055e0ab411c8111003a0c5417c92dc80c3002492e92d10c7a01463e1801c802700bc018834d00121c2c00a80510066015c009817a80af3d0478782c51e0d01460178009021205dc83b404f801200546bf82891105011e004870480630024017870f001204247538ee30d223b32017c009230100ae11180098012007400a830b0056078c3c8816b005e204440b88191f161d343e987bf008e00c41514047802a1e4404e858307be073405b814302b6193435a8057035100c600f8149002a0804070811900de30940f8402f813a160c00a8fed01fe0184097402b805e02ac5b88759103a00aa017c01502b6453c94a808a805747f40ad400980563e0c0158015028200cc018804703c604bc004801f073a050c182809c8013011c00480e900560fdc00a8031071201f49ad80f1016600440bc88b1029a21dc122816d0a790026023801505160024082815517d600bc16a4009802a019400440478eca00aa018c0311f0600ae0158082806307340188765018500c60e6802b059a00ac15f92e103c60f9400a80c703fa03d4098852b010900ae00a80310026011c0158031080a005400e8709028602740a8864d01de0e2c79f83bb0bae4d1c7a24047805600c42028015009e0072015c031080a007c003801d0e12050c01982df008e078c97a802b025d011e00a818300a100c62028089003a0a8c0238033003e05241e680150062096c1738f8b1f1a1e940d6855100560e5c0a1403181120f3405c8031103a1eb40bd840a8063070400e80150056047401880fe8113007402380330e660422023c0b9002a03f462d887f0212050c9d0857f02b500763848047002a024404480cb003a078c241811b01ae0424050827304e23074369812e803b0054065801d22163584084816104a60f0402c888282c3007c00a83c70336061c732868b0d2639bc735834d10c209c44c64089810602440448161021205cc7534089811204240c8c1771d4d061e00f83c709550226048804701120c2c0c98047002a022c0c38373002a073c0ad81c10c5e04740f14161808e0054107808881ff050c187809c8123011c00c8091021203fc0c9809d03c2050a07fc0470032007c04e85830292011c04183cd02f6061c20587a70f523e3c3a686ff21d2190c35981c70c6a0c2c1dd816104923e9c66d4091813a020c0bd8187079a3f048654047802a004c3848091008e042407f85cb0742020c794817385ca050a07fc015012a0424009828b00ca03fc1b58303126e0af44c681770be23c746df82311e2903fe00a801301fe1c740bb40ff9e1e0e4402840478122167c38480150026011c07f8083013a050c187881d0f5a0c2c0c8803281ff005433b821f24c5011e00a8095003e083c023828b01fe24dc1c882bd0e8203c4266802124aa08f2048c709002a068c04886d502e619fc7b080951bbe06ac123853d1ee506be756800d228d06ae12791a3000105ce00a87090026042404886d51e5a3d840b986930bde3de2032cbeb01e201920c3c01f038905ce04886d51e5a0424345869104063fac7704089803e0f1c0cd8088829702fc898401f82e6007a05fc037042902e61db8173073d00fe13a827d007e4a3a03dc58908fa166c145832b07aa0af202fc1ab12e5011600481870a6e42141c580b880130024005c0950029002600a800b039a0e24004859f030e46ec5eb82ab03aa0ebc10684ef0236126403d400b802a004c1c581870016083405f82f30415002e05f800909de1c240018045029632ec005805f035d05f686881d482df17bc7f3413f92e6259c2f488190ef604fc495884b12da24f41d1889f128904fe4b6816f027e1dbc9f1894e816300640be81ef0162253c4b6837705fe05be0b78944816325cc4b385e9103610441ec8585125602c40be81f883df07bc4b380150e06086410e83fb0aca33b4495889120c620fa10ec21900320f6448c894f053225b210cc01520360e3c38185bd0a6e25bc4a78945043a25b210ac03d0235082615b892a84030fcc67941f182c209249aa41e1861e0c2c0e7c81d0f5a43b404141c587620edc16741ad816a0de409741898a7602d2076c0c9090503a61dd853f01da03a40c4884c8353135426781310a9e12440fe40ff83c606a40f880fe83530c0c15f80e5073624320cec9250b963b820b7c3db071a3e1411b93ad09ca48020b4c01512da259c94580190a5615f400a921112e647dc09886b50c8e1be440b87d309a903660148074813f012c0248e5080ff3b1c342818080d3162c0b78069033a19fc63085cb013e01fc3348b1d15ea2d3c06c824280ff49bc945807f02cd027e937858b2282436c07e81cf184a1502034c0c9023601a43c8809f1fbe067433f858b18c2490c28781cf02d105be0b7819d80d22ee49088b8482db026496d4169959e2cb44de86b10906086a03fc0810a8101a62c58c6115ea01fc55182190fc22c7416f8baf0afe01a47ed8215169d01fe0b4811902da2d3c03f816682db05a40b688c5174a0fbc2c58c6115ea4fc415d87a682db4d6c045416982d22d3c4638169169e03842c58c6115ea0f243d287a71f16))) (q (q (ReplayFast.packedGroup 6 0xa401c813300e61a443478e7901b201240268e6308de3982039c0a902aa032407280b3000207ec05a80bb00f219a403b8171021e034c08b86d51ce100a60548009016a02ec01486691cfe036402684691c61012e00080f501ca3f7c03c8076805300a45a98101027603947ef93c480530464348868f02c639e403f8ec301b209a4252804b009a3a1a00fc119023602a400480bb0166007c01481b30d2239e403f80d9094a013475b4029801239d40148b53061a385a014c029023206042528e97009a01d43958763046a38ac23a818a803f055401c813302ae049c0f3808301ca032427081b300e639d4014801f0ed61cc403a8049009a395463b849e80e71a443478e7906120364024809f1cba09a47314009817602cc054850f0cfe0024076811b0232061c051846908ea02fc351869d0172021404e8669028e05b403993d506d60e5412b835305a6064401081eb0942053c09881550056000465a865d0dca06fa0a7c14f009a036473c824b0c0a39ea06cc02918761d9c06c416383623aa2076c66902fe36ca004cda50c6a058c05481550232046c00480b9007203b404181e70cfe1a7425284a1237a00ac73a8d1120b634720b1c67f02c6367c23484751c5238b482d81471ce9058e0b184750d45058e6d28187013a02a40d281b11c7a3a541ca835300e6051e8de9237189902ee05480bb02aa020c00a80bb028e02640b18706828f02a40aa8099023600e408c800926fa02e433f80a902aa020c65684a50d3212840158be71aa6360c82d88308177061c04c811b033e02ec0dc8442817706e404c80b30152058c5f980f50232051c07f80bb0146066c42b80dc837306e404e92fe8373026405481c3028e0e541a98073019746f40658c4c833f026405980a90ba642b40a341638cd202a405a80b317e63b7c0d981bf02c6070c0a3841502e2066a0b1c119023632b404280b90072055484780011d8a058c6438e5700561a2c2508e6c806706ec019819f1b8e373c1178dda833f067c11582311ea5067e7ac823b1e99017e0fa819e806732b40dc81bd038a0704019803d038e44c402f41c788fa01ec27981ac838b360c2f7824c83831a540de81b908920704956901f0356407471a81a51ccd070680e805f80be3d620dec1b91bb606ee2f7842d0bde1e6c01941b9837206ec6ec82271b9d06ee0dd84f7037a407c0a381aa837b06ec2768be7195a041a0ddcbe7195a06b434a41b984563b120d6c033020e00f421985cd0b92113426541ab803202dc34a41a988ee45da023c0471b9208ac7a741a79d9e08bc760419d815a047407141998c2e002a0c9c61300150646050827904fe097c806406f80de08420c6c0c30112057c06389910a05023e04d808f016e015c217416b8bde05aa0b7c16f0016159c464416f8186002c0b785f283130fac31540698d3622e404d800a800301a4000416782ce00020c3c1890001060e12a800082f706f400040d581aa00020bcc18d000105660ac8000817702ec000417783760002092c1250001041e0838000812f025c0004129825200020bac773000105ce2ec800082d706e4000416183da00020afc2070001056e0f4800082a3490c000414983e600020a1c56b000104f62ef8000825f0d6400041219f86000208ed24d00010456195800082233124000410f866e0002084d3d1000104161b4800081ff4fa400040f5a3ee0002077c5b7000103a680d800081cb48bc00040e1903e0002063c5bf0001030e2cc8000817316cc00040b78a6e0002059c535000102b62cd8000815314ec00040a18b3a000204ec703000102462de8000811716ec00040898b720002042c5b50001020e2c5800080f71624000406f812a075a032ceb7044e3aea030c22d04663b0a02fc2471ec5016674f81991d39015e842800080a3000423e807b00a1003e00080030b36162407e800f0241014600085890656127405f9240809f00042c4846d1f86043c1474047845e08ec6e9403398c60002018c38d0e0d00be0c2819c8057069c2b8401da062000200ace19000100269368000800f017c4b3400180020024084870501410006000800704d200ba000c00704d202b400386190012007400582510001002e2f786368003007400a8001071200240038619184a4c2c3eb815e800300240848001039a05da000c00704d2002438782650016068c30c813d1b7e3c3c01480010e561d8c8ce8f2b0fae3c8c2f686e71e59007602391ed0039007e32286492075001e00380150132025413985ef001218dc30987050056007c0198057083e05ea015c0090e0a107c00e401f800e002400a85ef04e6026431b816f03ed004e1fb8f870555001e3138009002a004c0188007006600ac1ef826f022a002400a879107420e341c38109003e013c2b985490b063fcc13682d105860c5c05583d707ea02a2027c0150f220e4c00c838d06d6013c2958009002a1e442e583a1071a0e1c1b583bb0df2204440b878f0046039412e82f71e4e363c1e9829323e5013e00480150f220e841dd80cc8057001c0098031005607341c680c28057078c019802b0012042400a90e1052100ae1c6839303b5001e018800902121c240c8801300620dac0158643009e078c041801f000e2f12027c5eb04de013a015c709002a48dc028800902123b8c75382e30055014600481091a1e) (ReplayFast.packedGroup 6 0x1c08f8f8302aa003c09b4005802602b408e8469015a004c08e808100f60a3c15e847d000a013421480290ce619bc0f2820506c500a60568013023a01ec14781050052046423e804d0f6a002423a8707006244f2014c4770025007e69980dc803b004c04c85d28037006c08185ef003a02fc063401d803e007408a8012803b004c00e8007215a232a00fc119020617bc009861501d604ac0318005020d00760098149017e232a00dc15f22e5005e04c801381c60674003801e801b024423b800d018604148bb400d801a0672008c2251c91003e08080b4801b000c2a0400583d6001415e80ce800f005c001c0a9000600040c98199025e4072001c0070152000c00980b700221a54056800d194208ac5e34007815200040018013016e3b0c01580071952003c00840178002002c0a840138016000438380950212000404880a9000e3b32005c393002602a401c8001002e006c00581c9008d002e0008039002602a41c980170036002c00e8051209100760008039002602a41c9801b02fa004200dd1ad21c601b4236827a802f004c05481a3042e06a40d58010801f02b4006400b8026002c07a81d110a9002e00580130152000c007801b00f60fe401c800102123f4c00b8415003a049414291ad056900763218087020e04b40ec80d51075005e03d8fd717ae0354092883b020d002e1c4800b00264b2c94082510392223a005c3f9002602a4000800b032618647e59280801f006c00980a901e6005c007401b802602a401c8001003600ac0a0927317d219a436a8029022e06cc7af401b8072006c90482b28037000400980a9000e172c4928ec4802700e400d8095008600044b78013005a0aac1ee892b12e6015c4b385cb01b6249400e8de11e3e0b8447f402d8026000400d809512e600e41c9841f12de010c36a818500ae259c00e8f21005a3db45f686471dc100b634486851ece01a4770401d80ae013a009c01b072602547eb8039083e00bc00980570059004e1fc801b0726105c1d582d7050e3f5c01c809512de010c0008013045205347f58057036e00d400e402f803602541c98fd70072107c02b8251005b1b54016401d81b600da00dc01b07123e0c9bc81df028a077200dc01b02060e4c01c81df03ba0104091806b084e068200dc01b0712077c00e85ef0082031a00dc03d007202441c9802f03ba015c02f802d1d1e006a01ec039113a1b540ef81dd06ba4e8c7c1803e806f013c01b40398072000401e80b702dd00f61c9809b016e012201cc08f072602dc02b80b702a602dc3dc402f812e067200dc0a9012e006c07380a107f6047420b83dd005b0274017401b805a02a47be801b03be048c0d0806b01c100b6054802d00d600e47be81a1024616c201cc0970152039c8ec8280805b025c054824101c2109c073401b8336025c054805d1072006c086847301c1000601c804512de0b2c016804502f625bc98580ab012e0dac0008aa3175e292c2c0861b170900e601e802d2616440c31a8039094a1ed434e403d805a05ec01e404b921a25b201cc02d0152026c2744037856e012a016c02d0072016c048803700b2040c34d8111200e019202cc27300b100de022803900ae1a52016c04500c201b40339007035e09ec01b802d06cd019e01c805680c300e402d806100f64464097869701dd01960ce80710411018601c804500c2315402f4061820600dc21885f9029a06d202dc03900b5016602c8061034d016e02b91c280b3019475c4045818602dc08e88590ca6407405b8045085a264402a404b818224aa024c1df0882040c020816a807b25b44ab85150986176a01cc039016e02a40d1803d008e4074008c01100cd011e0398121025e00447618093200500f600180ad035600340848ca1178e08ac65482dd00b100e605b846d035200f404281c9016e00e402180a9031e46b40909119025e04a402d8677180a03e201ec109035100e604a804b0236012406480c50152035c03d8119000602dc33f91ad029602f4219849b092a00f402380b90d3a029c03e82db015e15c409381d507220f9c01c834f259101ce0849139025d012e05486eb0235012605480e280230124118822b1d75003603d81ad092e49040258011001a044a033ceb701263b0a02cc47d015a019c0974001800225ba028d093025d013e28a813f1209013605684a68097124c5f4403d807a10cc2e684f1238604640018063015e041a024cdaf045e36a2015c0a90296025401580a904ed00ae054802b01c5011e04e80bc805702a48d681d3023602a487381d3023603140e88119039602dc05491310dd610cc015838b00731b5c13c91d300da1a7408b80471cd238dc7bb8ddd0cea3bea019c083011500ae019868d0d22037c6dd823121ae3c42014c0090056037c014867f0232038c05f8433212603dc007402b8012052a014c00922ee0144027401f80a21502004c0990232046c00480bb016602a400f802902aa00e409981e7010600ac0d9807280570124348868317a636fc0158dbc809336e45ee86851baa00ac6e840298176002400f8049005236aa024c0a9016a02cc02581011b3900a63488da4803f051c0548009016a02ec0598029003e012402581011c2d012623a8058803f00a400f811b0152055406485dd1d4500ae05c84a1005500a600f81190236002405d80b30152)) (q (ReplayFast.packedGroup 4 0xdfc1ff87df02ba003200bc0ad000a005c04e80e90116008c0008083071a055407d4017800a25b40c4800e802b00140254013870e4f8c2e58f3c80230014159400f800a255a006c005121200140b2896c801302c44844007800a24d41718950800b001c0028013015a020405f91bd20fa10d42f780af0bea1a74006808908ee002408c811b02ce03c4250802101ba43d48889204801b001c05f8005002610d40688559010a0034220818302b206540c6400d800e02fc00284350b9a172436880d1010a17bc83e8054800f001c00980b30882050c0c1817902be056c00d917302b203f40468195218d001e0038005003202b4007800d0066046408d80f1002e00541cc80dd032e004200ac013015a0014006803302360464078801f01fa00542ae80ff02c2024400380190102007401381550012004415880a500a6066a013ccc3046e0e0c4c28fff0099007e13c803b003e032a00bc00f012211d4009400f8e0e001c002801d001e066c00b93e30b95005e009801d000e003c0cd8f83005200140048017070e042a007c013013200a408d800f0f6a046c0558007000a00b47c186d50056009a016c0050026001c0aa800900dd00ae109801918d6191c9cc400f8052003c3348f83023d00a60028013010202b404180e502e619042e58008801f) (q (ReplayFast.packedGroup 3 0x14008894e800f0004002800f12e6009400340158fea432a008c001000a003c001801912e6259c1e190ca80070004001840502a1003e0078405015a000403d87070115003e002800f12ae00440bb8f83000a25b400580b5128a0df400b4011800a25bc00580b512da005448480f50e4a04c409a892a801f003c002800b016a253c1bb801102ee25b400bc001000a002c05a824912e6086c35a857f0f0a033448486490e4a24aa00ac3d90271003611f8001800a005c4a78001027a003400280b512ae24641bf83ef002900360028001257225bc05a800d02ea07fc4a2400d815a001495c896f000202d4290813d12ae) (ReplayFast.packedGroup 2 0x14001800b001e00040b48f830011000600280010006003c4b389730c8e25b435a800b00322514334837d108e004c4a74003800a255c0008005001e259c4b9800300320054002800112e60b94495800f080a259c38386470022001c35a800c8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30186 : (runProg 6 (evenMask 217) (s30186,get4 s30186 0) p30186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h62 h63 h64 h80 h84 h88 h98 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R Z5095 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z6048,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,Z4219,Z174,Z174⟩,⟨Z1042,(R Z5261 u106 106),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6266,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2841,(R (R Z7409 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z341 103),(R Z4755 u8 8),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,Z5522,Z1307,Z1307⟩,⟨Z2235,Z6432,Z2235,Z2235⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7576 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z545,(R Z4930 u106 106),Z545,Z545⟩,⟨Z1440,(R Z5734 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2336 45),(R Z6650 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3545⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z3974 u8 8),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6088,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4418 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨(R u103 Z2019 103),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z429,(R Z4802 u8 8),Z429,Z429⟩,⟨Z1350,(R (R Z5580 u63 63) u127 127),Z1350,Z1350⟩,⟨(R u60 Z2252 60),(R Z6476 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3331,(R Z7671 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z564,Z4974,Z564,Z564⟩,⟨(R u29 Z1474 29),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4035 u8 8),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z926,(R Z5172 u106 106),Z926,Z926⟩,⟨(R u103 Z1796 103),(R Z6140 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2731,(R (R Z7300 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z284,Z4555,Z284,Z284⟩,⟨Z1149,(R (R Z5442 u63 63) u127 127),Z1149,Z1149⟩,⟨Z2083,Z6352,Z2083,Z2083⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z483,(R Z4833 u8 8),Z483,Z483⟩,⟨Z1380,Z5621,Z1380,Z1380⟩,⟨(R (R Z2292 u106 106) u124 124),Z6528,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3388,(R Z7729 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z593,(R (R Z5011 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1497 93),Z5958,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z6848 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1017 84),Z5223,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,Z6198,Z1837,Z1837⟩,⟨(R Z2782 u126 126),(R Z7362 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z300,(R (R Z4691 u63 63) u127 127),Z300,Z300⟩,⟨Z1205,(R Z5474 u106 106),Z1205,Z1205⟩,⟨Z2198,Z6392,Z2198,Z2198⟩,⟨(R u60 Z3056 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z518,(R (R (R Z4867 u8 8) u63 63) u127 127),Z518,Z518⟩,⟨Z1408,Z5675,Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R Z6598 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R (R Z7817 u64 64) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5050 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z6006,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z745 u16 16),Z5104,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1628 u64 64),Z6058,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2587 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,Z4314,Z178,Z178⟩,⟨(R u93 Z1077 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z6278,Z1940,Z1940⟩,⟨Z2847,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1322,Z5533,Z1322,Z1322⟩,⟨Z2239,Z6444,Z2239,Z2239⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7616,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z550,(R (R Z4936 u63 63) u127 127),Z550,Z550⟩,⟨Z1445,(R (R Z5749 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2357 109),Z6668,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3990 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1750 98),Z6096,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u60 Z2645 60),(R Z7229 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z244,Z4454,Z244,Z244⟩,⟨Z1127,Z5420,Z1127,Z1127⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6326 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2927 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4809 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,⟨(R u60 Z2256 60),(R Z6484 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3351,(R (R Z7681 u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z569,Z4981,Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R Z5810 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2456 u64 64),(R (R Z6784 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z957 u20 20),Z5179,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1808 103),Z6148,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 Z2749 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z288,(R (R Z4586 u63 63) u127 127),Z288,Z288⟩,⟨Z1167,Z5448,Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z6360,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z496,(R Z4840 u8 8),Z496,Z496⟩,⟨Z1388,(R Z5634 u106 106),Z1388,Z1388⟩,⟨(R u45 Z2301 45),Z6574,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3427,(R Z7769 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z600,(R (R Z5020 u63 63) u127 127),Z600,Z600⟩,⟨(R u29 Z1502 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6854,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4162 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1024 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u98 Z1846 98),Z6220,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2786 u126 126),Z7386,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4719 u63 63) u127 127),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5480 u63 63) u127 127),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2211,(R Z6402 u88 88),Z2211,Z2211⟩,⟨(R u60 Z3066 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z525,(R (R Z4883 u8 8) u106 106),Z525,Z525⟩,⟨Z1412,Z5693,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z6612 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3491,(R Z7822 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5060,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨(R u49 Z2531 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,(R (R Z5114 u63 63) u127 127),Z750,Z750⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6070 u104 104),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z182,Z4331,Z182,Z182⟩,⟨Z1095,(R Z5278 u106 106),Z1095,Z1095⟩,⟨(R Z1949 u34 34),(R (R Z6296 u16 16) u80 80),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2856,(R (R Z7421 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4773 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,(R (R Z5550 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2243,(R Z6460 u88 88),Z2243,Z2243⟩,⟨Z3317,(R Z7654 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z556,Z4960,Z556,Z556⟩,⟨(R u84 Z1453 84),(R Z5770 u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2382,Z6680,Z2382,Z2382⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4002 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z905 u20 20),Z5148,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z6112 u16 16) u80 80),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2666,Z7262,Z2666,Z2666⟩⟩,⟨⟨Z267,(R (R Z4511 u63 63) u127 127),Z267,Z267⟩,⟨Z1141,(R (R Z5430 u63 63) u127 127),Z1141,Z1141⟩,⟨(R u103 Z2029 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2942,(R (R Z7441 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4816 u8 8),Z459,Z459⟩,⟨Z1360,(R (R Z5607 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u60 Z2261 60),(R Z6502 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3357,Z7712,Z3357,Z3357⟩⟩,⟨⟨Z579,Z4991,Z579,Z579⟩,⟨(R u93 Z1489 93),(R Z5843 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6788 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4106,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z967 84),(R (R Z5189 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1823,Z6158,Z1823,Z1823⟩,⟨Z2763,(R Z7324 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z292,(R (R Z4618 u63 63) u127 127),Z292,Z292⟩,⟨Z1190,Z5459,Z1190,Z1190⟩,⟨(R Z2158 u34 34),Z6376,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7470 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z506,(R (R Z4852 u8 8) u106 106),Z506,Z506⟩,⟨Z1393,(R (R Z5646 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u45 Z2308 45),Z6582,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3452,Z7776,Z3452,Z3452⟩⟩,⟨⟨Z607,(R Z5036 u106 106),Z607,Z607⟩,⟨(R u29 Z1506 29),Z5980,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R Z6859 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3708⟩⟩,⟨⟨⟨Z150,Z4175,Z150,Z150⟩,⟨(R u84 Z1031 84),Z5243,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,Z6238,Z1853,Z1853⟩,⟨Z2817,Z7395,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z330 103),(R Z4738 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1278,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1278,Z1278⟩,⟨Z2219,Z6416,Z2219,Z2219⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7509 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z535,(R (R (R Z4897 u8 8) u63 63) u127 127),Z535,Z535⟩,⟨(R u60 Z1417 60),(R Z5710 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),(R Z6620 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3501,(R Z7831 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z692 u16 16),Z5069,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),(R Z6026 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),Z6956,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z5121,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1654 u88 88),Z6080,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2605 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4355,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1106,(R (R Z5284 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u98 Z1968 98),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2871,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z4783 u8 8) u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1344,(R Z5567 u106 106),Z1344,Z1344⟩,⟨Z2247,(R Z6468 u88 88),Z2247,Z2247⟩,⟨Z3321,(R (R Z7662 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z560,Z4968,Z560,Z560⟩,⟨(R u29 Z1469 29),(R (R Z5785 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),Z6696,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4023 u8 8) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z921 84),Z5159,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1786 u39 39),(R Z6124 u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2682 49),(R Z7291 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R Z4527 u106 106),Z276,Z276⟩,⟨(R Z1145 u88 88),(R Z5436 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2047,(R (R Z6344 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u60 Z2962 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z472,(R Z4821 u8 8),Z472,Z472⟩,⟨Z1368,(R (R Z5616 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2277,Z6516,Z2277,Z2277⟩,⟨Z3375,Z7720,Z3375,Z3375⟩⟩,⟨⟨(R Z588 u16 16),Z5003,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5859 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6821 u88 88) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z5215 u106 106),Z979,Z979⟩,⟨Z1827,(R Z6166 u64 64),Z1827,Z1827⟩,⟨Z2773,(R Z7341 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z296,(R (R (R Z4669 u63 63) u106 106) u127 127),Z296,Z296⟩,⟨(R Z1197 u88 88),(R Z5466 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2162 u34 34),Z6384,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7476 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4859 u8 8),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1400,Z5658,Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6590,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R Z7803 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z614 u80 80),Z5042,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5996,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2517 113),Z6864,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4195,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5254,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u98 Z1860 98),Z6252,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u103 Z2829 103),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z334,(R Z4747 u8 8),Z334,Z334⟩,⟨(R u93 Z1292 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,Z6424,Z2225,Z2225⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7552,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z541,Z4916,Z541,Z541⟩,⟨Z1425,Z5720,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6638,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3528,(R Z7842 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z696,Z5090,Z696,Z696⟩,⟨(R u93 Z1581 93),Z6038,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6979 u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z721 u80 80),Z5096,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1604 u127 127),Z6050,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2577 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4226 u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1044 29),Z5262,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6268,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2843,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z342 103),(R Z4759 u8 8),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1315,Z5526,Z1315,Z1315⟩,⟨Z2236,Z6434,Z2236,Z2236⟩,⟨Z3310,Z7581,Z3310,Z3310⟩⟩,⟨⟨Z546,Z4931,Z546,Z546⟩,⟨(R u84 Z1441 84),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6656,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3546⟩⟩,⟨⟨⟨Z35,(R Z3975 u8 8),Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z5133,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6090,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4422,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,(R (R Z5302 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u103 Z2021 103),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4803 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5587,Z1353,Z1353⟩,⟨Z2253,(R Z6478 u88 88),Z2253,Z2253⟩,⟨Z3333,(R (R Z7672 u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z565,(R (R Z4978 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1477 29),Z5803,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z927,(R Z5173 u106 106),Z927,Z927⟩,⟨(R u103 Z1797 103),Z6142,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2734,(R (R Z7302 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z285,(R Z4561 u106 106),Z285,Z285⟩,⟨Z1154,Z5443,Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R Z6354 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z486,(R Z4834 u8 8),Z486,Z486⟩,⟨Z1381,(R (R Z5624 u63 63) u127 127),Z1381,Z1381⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6530 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3408,Z7730,Z3408,Z3408⟩⟩,⟨⟨Z594,(R Z5014 u106 106),Z594,Z594⟩,⟨(R u93 Z1498 93),Z5962,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),Z6849,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4150,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1018 84),Z5224,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1838,(R Z6202 u104 104),Z1838,Z1838⟩,⟨Z2783,(R Z7371 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z314,(R (R Z4705 u63 63) u127 127),Z314,Z314⟩,⟨Z1210,Z5475,Z1210,Z1210⟩,⟨Z2199,Z6394,Z2199,Z2199⟩,⟨(R u60 Z3060 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z519,(R (R Z4869 u8 8) u106 106),Z519,Z519⟩,⟨Z1409,(R (R Z5679 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u109 Z2320 109),(R Z6602 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,Z7818,Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5053 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z6008,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),(R Z5108 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6060,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4318,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1082 93),Z5268,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u34 34),Z6280,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2850,(R (R Z7416 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u103 Z346 103),(R Z4769 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1323,(R Z5535 u106 106),Z1323,Z1323⟩,⟨Z2240,(R Z6446 u64 64),Z2240,Z2240⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7617 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z551,Z4953,Z551,Z551⟩,⟨(R u84 Z1447 84),(R Z5754 u106 106),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2359 109),Z6674,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3991 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5143,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1751 98),Z6106,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2651 u20 20),(R (R Z7230 u88 88) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z247,(R (R Z4465 u63 63) u127 127),Z247,Z247⟩,⟨Z1131,Z5422,Z1131,Z1131⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6328 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R Z5601 u106 106),Z1357,Z1357⟩,⟨(R u60 Z2258 60),(R Z6486 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3352,(R (R Z7686 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z573,Z4985,Z573,Z573⟩,⟨(R u93 Z1486 93),(R (R Z5813 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z958 u20 20),(R (R Z5182 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1809 103),Z6152,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2750,Z7309,Z2750,Z2750⟩⟩,⟨⟨Z289,(R (R Z4587 u63 63) u127 127),Z289,Z289⟩,⟨Z1170,(R (R Z5453 u63 63) u127 127),Z1170,Z1170⟩,⟨(R (R Z2133 u97 97) u106 106),Z6366,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u60 Z3009 60),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z497,(R (R Z4842 u8 8) u106 106),Z497,Z497⟩,⟨Z1389,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z6576,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3433,(R Z7770 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z601,(R Z5022 u106 106),Z601,Z601⟩,⟨(R u29 Z1503 29),Z5974,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R Z6856 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4163 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1025 84),Z5238,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u98 Z1847 98),Z6228,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2787,(R Z7387 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4733 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5488 u106 106),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2212,(R Z6404 u88 88),Z2212,Z2212⟩,⟨(R u60 Z3067 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z529,(R (R Z4884 u8 8) u106 106),Z529,Z529⟩,⟨Z1413,(R (R Z5697 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2324 109),(R Z6614 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,(R Z7826 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5062,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z6950,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z5117,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1639,(R Z6072 u104 104),Z1639,Z1639⟩,⟨(R u113 Z2602 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4334,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1096,Z5279,Z1096,Z1096⟩,⟨(R u98 Z1956 98),(R (R Z6298 u16 16) u80 80),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2859,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4774 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1335,Z5554,Z1335,Z1335⟩,⟨Z2244,(R (R Z6462 u88 88) u104 104),Z2244,Z2244⟩,⟨Z3318,(R Z7655 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z557,Z4961,Z557,Z557⟩,⟨(R u84 Z1456 84),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2383 45),Z6690,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z906 u20 20),(R Z5150 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z6114,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u84 Z2667 84),Z7275,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z269 u8 8),Z4513,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1142 u88 88),Z5432,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,(R (R Z6336 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2946,(R (R Z7442 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z460,(R Z4817 u8 8),Z460,Z460⟩,⟨Z1362,Z5608,Z1362,Z1362⟩,⟨(R u60 Z2262 60),Z6506,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3359,Z7715,Z3359,Z3359⟩⟩,⟨⟨Z580,Z4996,Z580,Z580⟩,⟨(R u93 Z1490 93),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,(R (R Z6790 u16 16) u80 80),Z2467,Z2467⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4117 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z968 84),Z5210,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1824,Z6160,Z1824,Z1824⟩,⟨Z2764,(R Z7332 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z293,(R (R Z4619 u63 63) u127 127),Z293,Z293⟩,⟨Z1193,Z5460,Z1193,Z1193⟩,⟨Z2159,Z6378,Z2159,Z2159⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7471 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4854 u8 8),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1394,(R (R Z5649 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R u45 Z2312 45) u61 61),Z6584,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3454,Z7782,Z3454,Z3454⟩⟩,⟨⟨Z611,(R Z5037 u106 106),Z611,Z611⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5984 u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2512 113),(R Z6861 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4186 u63 63) u127 127),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,Z6242,Z1854,Z1854⟩,⟨(R u103 Z2819 103),(R Z7397 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z331,(R Z4741 u8 8),Z331,Z331⟩,⟨(R u93 Z1281 93),Z5495,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,(R Z6418 u104 104),Z2220,Z2220⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7511 u64 64) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z536,(R (R (R Z4900 u8 8) u63 63) u127 127),Z536,Z536⟩,⟨Z1419,(R (R Z5716 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2329,(R Z6624 u104 104),Z2329,Z2329⟩,⟨Z3505,(R Z7832 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5072 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),Z6030,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2553 113),(R Z6973 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,Z5122,Z776,Z776⟩,⟨(R Z1655 u80 80),Z6082,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4366 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1107,(R Z5292 u106 106),Z1107,Z1107⟩,⟨(R u98 Z1969 98),(R (R Z6308 u16 16) u80 80),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2877,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4799 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1347,Z1347⟩,⟨(R u60 Z2248 60),(R Z6470 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R (R Z7663 u88 88) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z561,Z4970,Z561,Z561⟩,⟨(R u29 Z1470 29),(R Z5796 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6704,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4027 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z922 84),Z5160,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1787 u39 39),Z6128,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,(R (R Z4549 u63 63) u127 127),Z277,Z277⟩,⟨Z1146,Z5437,Z1146,Z1146⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u62 Z2965 62),(R (R Z7455 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z475,(R Z4822 u8 8),Z475,Z475⟩,⟨Z1369,(R Z5618 u106 106),Z1369,Z1369⟩,⟨Z2286,Z6520,Z2286,Z2286⟩,⟨Z3382,Z7721,Z3382,Z3382⟩⟩,⟨⟨Z589,(R Z5005 u106 106),Z589,Z589⟩,⟨(R u93 Z1494 93),(R (R Z5865 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6823 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5216,Z980,Z980⟩,⟨Z1828,Z6178,Z1828,Z1828⟩,⟨Z2776,(R (R Z7342 u64 64) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z297,(R (R (R Z4670 u63 63) u106 106) u127 127),Z297,Z297⟩,⟨(R Z1198 u88 88),Z5468,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6386,Z2189,Z2189⟩,⟨(R Z3051 u127 127),(R (R Z7477 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4861 u8 8) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1403,(R (R Z5662 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z6592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,(R Z7804 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z615,Z5043,Z615,Z615⟩,⟨(R u93 Z1527 93),(R Z5998 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4202,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1039 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1869 u104 104),Z6258,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z335 103),(R (R (R Z4750 u8 8) u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1293 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7555,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4920 u63 63) u127 127),Z542,Z542⟩,⟨(R u60 Z1426 60),(R (R Z5724 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),Z6640,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3531,(R Z7851 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z714,Z5091,Z714,Z714⟩,⟨(R u93 Z1582 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z7004,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z722,Z5098,Z722,Z722⟩,⟨Z1606,(R Z6054 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z176,(R (R Z4250 u63 63) u127 127),Z176,Z176⟩,⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z6270,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2844,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z343,(R (R Z4761 u8 8) u106 106),Z343,Z343⟩,⟨Z1316,Z5527,Z1316,Z1316⟩,⟨Z2237,Z6438,Z2237,Z2237⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7586,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z547,Z4932,Z547,Z547⟩,⟨Z1442,(R (R Z5742 u63 63) u127 127),Z1442,Z1442⟩,⟨(R u45 Z2338 45),Z6658,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3979 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5137 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6092,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4430,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1119,(R (R Z5306 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u103 Z2022 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2902 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4804 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5593,Z1354,Z1354⟩,⟨(R u60 Z2254 60),(R Z6480 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3337,(R Z7674 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z567,Z4979,Z567,Z567⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5806 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2435,Z2435⟩,Z3614⟩⟩,⟨⟨⟨Z88,(R (R (R Z4047 u8 8) u63 63) u127 127),Z88,Z88⟩,⟨Z934,(R Z5174 u106 106),Z934,Z934⟩,⟨(R u103 Z1798 103),Z6144,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 Z2745 62),(R (R Z7304 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z286,(R Z4563 u106 106),Z286,Z286⟩,⟨Z1155,Z5445,Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R Z6356 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z488,(R (R (R Z4837 u8 8) u63 63) u127 127),Z488,Z488⟩,⟨Z1382,(R Z5632 u106 106),Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R Z6570 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R Z7731 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z595,Z5016,Z595,Z595⟩,⟨(R u93 Z1499 93),Z5968,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2495 49),Z6850,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1019 84),(R Z5228 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1839 u34 34),Z6206,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2784 u126 126),(R (R Z7376 u64 64) u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z317,(R (R Z4707 u63 63) u127 127),Z317,Z317⟩,⟨Z1216,Z5476,Z1216,Z1216⟩,⟨Z2209,Z6396,Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R (R Z7484 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z522,(R Z4872 u8 8),Z522,Z522⟩,⟨Z1410,(R Z5688 u106 106),Z1410,Z1410⟩,⟨(R u109 Z2321 109),(R Z6606 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3488,Z7820,Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5058,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),Z6010,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z5110,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6066,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z4322,Z180,Z180⟩,⟨(R u93 Z1083 93),(R Z5270 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1946 u34 34),Z6288,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2852,(R (R Z7418 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z347,(R Z4770 u8 8),Z347,Z347⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨Z2241,(R Z6452 u88 88),Z2241,Z2241⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z554,Z4956,Z554,Z554⟩,⟨(R u84 Z1450 84),(R (R Z5760 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2364 109),Z6676,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5144,Z883,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6108,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u84 Z2661 84),(R Z7232 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z255,(R (R Z4466 u63 63) u127 127),Z255,Z255⟩,⟨Z1139,Z5426,Z1139,Z1139⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6330 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4814 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨(R u60 Z2259 60),(R Z6488 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3353,(R (R Z7687 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z574,Z4986,Z574,Z574⟩,⟨(R u93 Z1487 93),(R Z5838 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6786 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z959 u20 20),Z5183,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1815 u97 97),Z6154,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u62 Z2754 62),(R Z7320 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z290,(R Z4595 u106 106),Z290,Z290⟩,⟨Z1172,Z5455,Z1172,Z1172⟩,⟨Z2152,Z6368,Z2152,Z2152⟩,⟨Z3041,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z499,(R Z4844 u8 8),Z499,Z499⟩,⟨Z1390,Z5639,Z1390,Z1390⟩,⟨(R u45 Z2303 45),Z6578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,(R Z7771 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z605,Z5023,Z605,Z605⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5976,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2508 113),(R Z6857 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4170,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),(R Z5240 u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u98 Z1848 98),(R (R Z6234 u16 16) u80 80),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2810 u39 39),Z7388,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z328,(R Z4736 u8 8),Z328,Z328⟩,⟨Z1254,(R Z5489 u106 106),Z1254,Z1254⟩,⟨Z2217,Z6408,Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R Z7503 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z530,(R (R (R (R Z4888 u8 8) u63 63) u106 106) u127 127),Z530,Z530⟩,⟨Z1414,(R (R Z5701 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R Z6616 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3498,Z7828,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5066 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z6020,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R Z6951 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z5118,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1645,Z6074,Z1645,Z1645⟩,⟨(R u113 Z2603 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4341 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1099,Z5280,Z1099,Z1099⟩,⟨(R u98 Z1957 98),(R (R Z6300 u16 16) u80 80),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2867,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4777 u8 8) u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1341,(R (R Z5558 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u60 Z2245 60),(R (R Z6464 u88 88) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3319,(R (R Z7659 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z558,Z4962,Z558,Z558⟩,⟨(R Z1462 u124 124),(R (R Z5778 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2386 45),Z6692,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z907 u20 20),(R (R Z5156 u63 63) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6118,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u84 Z2673 84),Z7278,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z270 u8 8),Z4515,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1143 u88 88),Z5433,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2042,(R (R Z6340 u16 16) u80 80),Z2042,Z2042⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z465,(R (R Z4819 u8 8) u106 106),Z465,Z465⟩,⟨Z1363,(R Z5610 u106 106),Z1363,Z1363⟩,⟨Z2273,Z6508,Z2273,Z2273⟩,⟨Z3372,Z7716,Z3372,Z3372⟩⟩,⟨⟨Z581,Z4997,Z581,Z581⟩,⟨(R u93 Z1491 93),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,(R (R Z6791 u16 16) u80 80),Z2473,Z2473⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4118 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z969 84),Z5211,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1825,Z6162,Z1825,Z1825⟩,⟨Z2770,(R Z7334 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z294,(R Z4649 u106 106),Z294,Z294⟩,⟨(R Z1195 u88 88),(R (R Z5463 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2160 u34 34),Z6380,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4855 u8 8),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1395,Z5654,Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R Z7797 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R Z612 u80 80),(R Z5038 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),Z5986,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4187 u63 63) u127 127),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5251 u106 106),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u98 Z1858 98),(R Z6246 u88 88),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2820,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z332,(R Z4742 u8 8),Z332,Z332⟩,⟨(R u93 Z1286 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R Z6420 u104 104),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7534,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z537,Z4911,Z537,Z537⟩,⟨(R u60 Z1420 60),(R Z5718 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩,⟨⟨(R Z694 u16 16),Z5088,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z6034,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z6974 u88 88) u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5123,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6084,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,Z4370,Z189,Z189⟩,⟨Z1108,(R Z5294 u106 106),Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R (R Z6314 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4800 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R (R Z5576 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2249,(R Z6472 u88 88),Z2249,Z2249⟩,⟨Z3325,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z562,(R Z4972 u106 106),Z562,Z562⟩,⟨(R u29 Z1471 29),(R Z5797 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4033 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z923 84),Z5161,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1788 u39 39),Z6134,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z281,(R (R Z4550 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1147 u88 88),Z5438,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7459 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z476,(R (R (R Z4825 u8 8) u63 63) u127 127),Z476,Z476⟩,⟨Z1370,Z5619,Z1370,Z1370⟩,⟨(R (R Z2289 u106 106) u124 124),Z6522,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3384,Z7724,Z3384,Z3384⟩⟩,⟨⟨(R Z590 u16 16),Z5006,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1495 93),Z5954,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6825 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,Z5218,Z982,Z982⟩,⟨Z1835,Z6182,Z1835,Z1835⟩,⟨Z2779,(R Z7345 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z298,(R (R (R Z4671 u63 63) u106 106) u127 127),Z298,Z298⟩,⟨(R Z1199 u88 88),Z5469,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2191,Z6388,Z2191,Z2191⟩,⟨(R u60 Z3054 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z512,(R Z4862 u8 8),Z512,Z512⟩,⟨Z1406,(R (R Z5671 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6594,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R Z7808 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5046 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R Z6000 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6872,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3718⟩⟩,⟨⟨⟨Z172,Z4206,Z172,Z172⟩,⟨(R (R u84 Z1040 84) u88 88),Z5258,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6260,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2835 u127 127),(R (R Z7406 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4753 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1299 93),Z5516,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,Z6428,Z2231,Z2231⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7565 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,Z4923,Z543,Z543⟩,⟨(R u60 Z1429 60),(R Z5732 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z6644,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3536⟩,⟨⟨(R Z718 u80 80),Z5092,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7011 u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z724,(R (R Z5101 u63 63) u127 127),Z724,Z724⟩,⟨(R Z1627 u16 16),(R Z6056 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2579 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4251 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1076 93),Z5264,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,⟨Z2846,(R (R Z7414 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z344 103),(R Z4764 u8 8),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1321,(R (R Z5531 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2238,Z6440,Z2238,Z2238⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7587 u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z548,Z4933,Z548,Z548⟩,⟨(R u84 Z1444 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6660,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5139,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6094,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),(R Z4442 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,(R (R Z5309 u63 63) u127 127),Z1120,Z1120⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6324 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4806 u8 8) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5597 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2255,(R Z6482 u88 88),Z2255,Z2255⟩,⟨Z3339,(R Z7679 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z568,Z4980,Z568,Z568⟩,⟨(R u93 Z1484 93),Z5807,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2446,(R (R Z6782 u16 16) u80 80),Z2446,Z2446⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4050,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R (R Z5177 u63 63) u106 106) u127 127),Z936,Z936⟩,⟨Z1800,Z6146,Z1800,Z1800⟩,⟨(R u62 Z2748 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z287,Z4575,Z287,Z287⟩,⟨Z1158,(R Z5447 u106 106),Z1158,Z1158⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z491,(R Z4838 u8 8),Z491,Z491⟩,⟨Z1383,(R Z5633 u106 106),Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R Z6572 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,(R Z7732 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z599,Z5017,Z599,Z599⟩,⟨(R u29 Z1501 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z6851,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1023 84),Z5230,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1840 u34 34),Z6218,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2785 u126 126),Z7383,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4718 u63 63) u127 127),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5477,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2210,(R Z6398 u64 64),Z2210,Z2210⟩,⟨(R u60 Z3062 60),(R (R Z7486 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z524,(R (R (R Z4875 u8 8) u63 63) u127 127),Z524,Z524⟩,⟨Z1411,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1411,Z1411⟩,⟨(R u109 Z2322 109),(R Z6608 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3489,Z7821,Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5059,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u126 126),Z6012,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2529 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z5111,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6068,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R Z7157 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4330,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1091,(R (R Z5276 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1948,(R (R Z6294 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2853,(R (R Z7419 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z380,(R Z4771 u8 8),Z380,Z380⟩,⟨Z1329,(R (R Z5541 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2242,(R Z6458 u88 88),Z2242,Z2242⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7642 u64 64) u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z555,Z4957,Z555,Z555⟩,⟨Z1451,(R Z5769 u106 106),Z1451,Z1451⟩,⟨(R (R Z2381 u106 106) u126 126),Z6677,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z904 u20 20),(R (R Z5147 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R Z6110 u16 16) u80 80),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u84 Z2664 84),(R Z7233 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z256,(R (R Z4510 u63 63) u127 127),Z256,Z256⟩,⟨Z1140,Z5427,Z1140,Z1140⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6332 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R Z4815 u8 8),Z455,Z455⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨Z2260,Z6500,Z2260,Z2260⟩,⟨Z3355,(R Z7710 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z575,(R (R Z4990 u63 63) u127 127),Z575,Z575⟩,⟨(R u93 Z1488 93),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6787 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4094 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z960 u20 20),(R (R Z5186 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z6156,Z1818,Z1818⟩,⟨Z2757,Z7321,Z2757,Z2757⟩⟩,⟨⟨Z291,Z4607,Z291,Z291⟩,⟨Z1186,Z5458,Z1186,Z1186⟩,⟨(R Z2157 u34 34),Z6374,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3045,(R (R Z7468 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z502,(R (R (R Z4848 u8 8) u63 63) u127 127),Z502,Z502⟩,⟨Z1391,(R (R Z5642 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u45 Z2306 45),Z6580,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,(R Z7774 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z606,(R (R Z5028 u63 63) u127 127),Z606,Z606⟩,⟨(R u29 Z1505 29),Z5978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R Z6858 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3707⟩⟩,⟨⟨⟨Z141,Z4174,Z141,Z141⟩,⟨(R u84 Z1030 84),Z5241,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1852,(R (R Z6236 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u103 Z2816 103),(R Z7394 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z329,(R Z4737 u8 8),Z329,Z329⟩,⟨(R u29 Z1255 29),(R Z5490 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,Z6414,Z2218,Z2218⟩,⟨(R u60 Z3072 60),(R Z7505 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z531,(R (R (R Z4893 u8 8) u63 63) u127 127),Z531,Z531⟩,⟨Z1416,(R (R Z5704 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R Z6618 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3500,Z7830,Z3500,Z3500⟩⟩,⟨⟨Z671,Z5067,Z671,Z671⟩,⟨(R u29 Z1556 29),Z6024,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6952,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z5120 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6078,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z185,Z4354,Z185,Z185⟩,⟨Z1105,Z5281,Z1105,Z1105⟩,⟨(R u98 Z1967 98),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2868,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4779 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1342,(R Z5566 u106 106),Z1342,Z1342⟩,⟨Z2246,(R Z6466 u88 88),Z2246,Z2246⟩,⟨Z3320,(R (R Z7661 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z559,(R (R Z4965 u63 63) u127 127),Z559,Z559⟩,⟨(R u29 Z1468 29),(R (R Z5782 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z6694,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4014 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z920 84),(R Z5158 u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,(R Z6122 u88 88),Z1765,Z1765⟩,⟨(R Z2675 u124 124),Z7281,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z275,(R Z4525 u106 106),Z275,Z275⟩,⟨(R Z1144 u88 88),Z5434,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2044,(R (R Z6341 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z471,(R Z4820 u8 8),Z471,Z471⟩,⟨Z1365,Z5613,Z1365,Z1365⟩,⟨Z2275,Z6512,Z2275,Z2275⟩,⟨Z3373,(R Z7717 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z585,(R (R Z5001 u63 63) u127 127),Z585,Z585⟩,⟨(R u93 Z1492 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4119 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z970 84),Z5213,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1826,Z6164,Z1826,Z1826⟩,⟨Z2772,(R Z7338 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z295,(R Z4659 u106 106),Z295,Z295⟩,⟨(R Z1196 u88 88),Z5464,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2161 u34 34),Z6382,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z3049 u124 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z509 u106 106),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1396,(R Z5656 u106 106),Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6588,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,(R (R Z7802 u64 64) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5041 u63 63) u106 106) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5994,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3713⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4194,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5253,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u98 Z1859 98),(R Z6248 u88 88),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u103 Z2823 103),(R (R Z7402 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4744 u8 8) u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),Z5499,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7547,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,Z4915,Z539,Z539⟩,⟨(R u60 Z1423 60),Z5719,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),Z6636,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3527,Z7840,Z3527,Z3527⟩⟩,⟨⟨(R Z695 u16 16),Z5089,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),Z6036,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),(R Z6975 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5126 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6086,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z4382,Z194,Z194⟩,⟨Z1111,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1111,Z1111⟩,⟨(R u103 Z2016 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4801 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,Z5577,Z1349,Z1349⟩,⟨Z2251,(R Z6474 u88 88),Z2251,Z2251⟩,⟨Z3327,(R Z7668 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z563,Z4973,Z563,Z563⟩,⟨(R u29 Z1473 29),(R Z5798 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6752 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4034 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),(R (R Z5164 u63 63) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1789,(R Z6138 u104 104),Z1789,Z1789⟩,⟨(R u113 Z2720 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z282,(R (R Z4551 u63 63) u127 127),Z282,Z282⟩,⟨Z1148,Z5439,Z1148,Z1148⟩,⟨(R (R Z2055 u8 8) u39 39),Z6350,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4831 u8 8) u106 106),Z478,Z478⟩,⟨Z1375,Z5620,Z1375,Z1375⟩,⟨(R (R Z2291 u106 106) u124 124),Z6524,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3385,(R Z7726 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z591 u16 16),Z5007,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),Z5956,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6828 u64 64) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R (R Z5221 u63 63) u127 127),Z988,Z988⟩,⟨Z1836,Z6190,Z1836,Z1836⟩,⟨(R Z2781 u126 126),Z7351,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z299,(R (R Z4690 u63 63) u127 127),Z299,Z299⟩,⟨Z1203,(R (R Z5472 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2197,Z6390,Z2197,Z2197⟩,⟨(R u60 Z3055 60),(R (R Z7480 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z513,(R Z4864 u8 8),Z513,Z513⟩,⟨Z1407,(R Z5673 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3463,(R Z7815 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z617 u80 80),Z5047,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),Z6004,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R Z6883 u64 64),Z2522,Z2522⟩,Z3719⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4218,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5259,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1906 109),(R Z6262 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,(R (R Z7408 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z340,(R Z4754 u8 8),Z340,Z340⟩,⟨Z1304,(R (R Z5520 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2232,Z6430,Z2232,Z2232⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7567 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z544,Z4926,Z544,Z544⟩,⟨(R u60 Z1432 60),(R Z5733 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6648,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3540⟩,⟨⟨(R Z719 u80 80),Z5093,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z6046,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z7017,Z2575,Z2575⟩,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30186 ok30186)
