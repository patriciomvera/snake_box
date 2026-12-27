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
private def s24362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497790006) (lf 57349) (lf 57349)) (node (lf 319523) (lf 8265105211006091182126) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 1071957876786708536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211025) (lf 1153035866164822072) (lf 7584211025) (lf 7584211025))) (node (node (lf 9740205143286557491204) (lf 864770300809052176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 138546787237960) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 6124994647185017716744) (lf 14430134419) (lf 14430134419)) (lf 17249042624)) (node (node (lf 44531361898509) (lf 7895990175650529263644) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857884217955877012) (lf 1130511268005314572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 114358739402766) (lf 8389402717) (lf 8389402717)) (lf 3506497)) (node (node (lf 118208171548823) (lf 7895990184446622285868) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 11007123492) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 129754720993336) (lf 15638241477) (lf 15638241477)) (lf 774708756306296856))) (node (node (node (lf 1089541) (lf 1135023665269669972) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 98963563331636) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 1130537660042870852) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104664576213) (lf 9002947964452679057476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624270987) (lf 9664593936) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 15033172046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653250196) (lf 7305649318299359805448) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227913)) (node (node (lf 114358941221000) (lf 1134992876326420508) (lf 114358941221000) (lf 114358941221000)) (node (lf 135802505322663) (lf 1130485979371716622) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338127) (lf 8560226076996030562318) (lf 6510338127) (lf 6510338127)) (lf 3211601)) (node (node (lf 7896026205551422750854) (lf 7822284272944942678060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 16846274670) (lf 16980091053) (lf 16980091053)) (node (lf 7986798631) (lf 17181491270) (lf 7986798631) (lf 7986798631)) (lf 954852741669879836))) (node (node (node (lf 11074117765) (lf 684626313029550096) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 12214452278) (lf 11208532105) (lf 11208532105)) (node (lf 15906513037) (lf 1044949473161969744) (lf 15906513037) (lf 15906513037)) (node (lf 135805928259766) (lf 8781713137456840015942) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155862459154448) (lf 698139315229851656) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 9076798001593970114710) (lf 8707754990291166740488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845)) (node (node (lf 46732801187861) (lf 774706004842872862) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 1098963530759962638) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 1153055654958497812) (lf 843877) (lf 843877)) (lf 3244399)) (node (node (lf 84122707067016) (lf 8265105209906579554348) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 1062939682415673380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638249700) (lf 17181884534) (lf 15638249700) (lf 15638249700)) (lf 878297596391964716))) (node (node (node (lf 4765048839) (lf 94567664025616) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 963875879145553984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 1130534364192292972) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072827) (lf 9076897090125446414440) (lf 2072827) (lf 2072827))) (node (node (lf 87420906365067) (lf 9298167903037351002136) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 1130534357481406472) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 1153052355618258952) (lf 1827037) (lf 1827037)) (lf 3162411)) (node (node (lf 7822230220957885309074) (lf 1008893184392675358) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548459) (lf 16845553686) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 114360215797796) (lf 1925283) (lf 1925283)) (lf 734170311808974864)) (node (node (lf 990878240020267148) (lf 8265006131814288850990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 1130531060959739942) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 7674737338654227218470) (lf 139104127590573) (lf 139104127590573)) (lf 95668451000366)))) (node (node (node (node (lf 1138821) (lf 105564055928896) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1135002771931398190) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 140749837656120) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577312605488510992464) (lf 1153051259327840312) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731907719) (lf 963849490866438160) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674252) (lf 14227767368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5704818709) (lf 90169080578056) (lf 5704818709) (lf 5704818709)) (lf 141304157438144)) (node (node (lf 1140957193) (lf 810733700068573212) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508519) (lf 1130517865075179532) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 135249460641806) (lf 8389369885) (lf 8389369885)) (lf 3195205)) (node (node (lf 100615985488019) (lf 810742495758942252) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 16845684774) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 17181376568) (lf 15906676901) (lf 15906676901)) (lf 864780748853870616))) (node (node (node (lf 4630585349) (lf 117658683834454) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 963869283820683316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028745) (lf 936857584546742342) (lf 7047028745) (lf 7047028745)) (node (lf 139104664330421) (lf 9003074065242245660740) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 24740957921293) (lf 702645112269930520) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 9298167936022699835476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7986667543) (lf 7674593206973476683784) (lf 7986667543) (lf 7986667543)) (lf 3178765)) (node (node (lf 12013707411) (lf 10469621788) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1130493675953225742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 1153049057485979662) (lf 15101321431) (lf 15101321431)) (lf 3408225)) (node (node (lf 31337759301641) (lf 94563235069996) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 16509788278) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 17181573200) (lf 15638257863) (lf 15638257863)) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 9298167919530025418806) (lf 15637733513) (lf 15637733513)) (node (lf 1062970472298791108) (lf 1130534362313244752) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1112522164304265398) (lf 1153052359779008582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537246853) (lf 105563317338136) (lf 10537246853) (lf 10537246853)) (node (lf 12282405043) (lf 747682759421771784) (lf 12282405043) (lf 12282405043)) (node (lf 5839069209) (lf 1153030365385375752) (lf 5839069209) (lf 5839069209)) (lf 3473695)) (node (node (lf 117108257235091) (lf 783713204097630238) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 747682760227078164) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 114359276273686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619)) (node (node (lf 101165338624136) (lf 9298167914032467279916) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231151800) (lf 1130534359360454692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726091) (lf 1153022670682914852) (lf 15906726091) (lf 15906726091)) (lf 94568939323436))) (node (node (node (lf 13355786375) (lf 7822203192758487072784) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 9298113881832055013440) (lf 11745452171) (lf 11745452171)) (node (lf 53331750412305) (lf 1108016360619688046) (lf 53331750412305) (lf 53331750412305)) (node (lf 14020088513050675347548) (lf 1153055660998295662) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 96217938927759) (lf 6346391615862070296604) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 1130538755527983112) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (lf 3309873)) (node (node (lf 1237015) (lf 963857189192777758) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 882790749182656534) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 134151425392676) (lf 1876069) (lf 1876069)) (lf 819744752043212816)) (node (node (lf 1302559) (lf 963865983540854830) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 1098969578946330662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 1153035864956862502) (lf 1957999) (lf 1957999)) (lf 95665028358190)))) (node (node (node (node (lf 1138823) (lf 10939383880) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 7822284277342989189172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047028807) (lf 936856485035114564) (lf 7047028807) (lf 7047028807)) (node (lf 16443662515) (lf 8560181070686570725444) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268778629) (lf 79172354031632) (lf 10268778629) (lf 10268778629)) (node (lf 3154468903) (lf 138546787516488) (lf 3154468903) (lf 3154468903)) (node (lf 134705007206597) (lf 108860778528776) (lf 134705007206597) (lf 134705007206597)) (lf 3219847)) (node (node (lf 79724190736521) (lf 7084369465202851627036) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 1130534357749841932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304989) (lf 7305649321597894688782) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 118208171532423) (lf 810742498443296812) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 16845930564) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455)) (lf 89620399128600))) (node (node (node (lf 2483200005) (lf 1135030262339436640) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 12080513076) (lf 12282355879) (lf 12282355879)) (node (lf 14027415749) (lf 1130533262130511942) (lf 14027415749) (lf 14027415749)) (node (lf 1103514964915290292) (lf 8707800060372300988486) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95117487743115) (lf 774702703623634968) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583686701) (lf 123159664394326) (lf 7583686701) (lf 7583686701)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 1130512367651176462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348688) (lf 90169885884436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162467)) (node (node (lf 1677893641) (lf 11543314476) (lf 1677893641) (lf 1677893641)) (node (lf 4228243487) (lf 747687708499165220) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 17181769832) (lf 16040911015) (lf 16040911015)) (lf 819744752982736926))) (node (node (node (lf 1543577607) (lf 86871082516496) (lf 1543577607) (lf 1543577607)) (node (lf 15637880969) (lf 138550679928886) (lf 15637880969) (lf 15637880969)) (node (lf 1062970471896088716) (lf 1130538760359821392) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 974953) (lf 9003074071839315427408) (lf 974953) (lf 974953))) (node (node (lf 1171471) (lf 10201137176) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 891797947497889800) (lf 16308953267) (lf 16308953267)) (node (lf 6510256153) (lf 9002947931467330224136) (lf 6510256153) (lf 6510256153)) (lf 3227941)) (node (node (lf 117108525703317) (lf 100066161770526) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288703129) (lf 1130511268542185492) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876163) (lf 17181098006) (lf 1876163) (lf 1876163)) (lf 3375485)) (node (node (lf 1302683) (lf 7822230230848925761582) (lf 1302683) (lf 1302683)) (node (lf 140750441906360) (lf 1130504672680280102) (lf 140750441906360) (lf 140750441906360)) (node (lf 68727060930667) (lf 8707755005684329529380) (lf 68727060930667) (lf 68727060930667)) (lf 954857689941966892))) (node (node (node (lf 11208417415) (lf 810727102596153360) (lf 11208417415) (lf 11208417415)) (node (lf 3020251149) (lf 1008911877164236864) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192721) (lf 76974940848136) (lf 62128917192721) (lf 62128917192721)) (lf 141304224719085)) (node (node (lf 711647915559436422) (lf 9297870667660967264284) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 698139315498287116) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 7305649320498383061004) (lf 1826971) (lf 1826971)) (lf 3359031)) (node (node (lf 30238650327059) (lf 1134993975838375966) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 936833944711200790) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 108862791794726) (lf 7047258149) (lf 7047258149)) (lf 954852740864573456)) (node (node (lf 10551960982613777399822) (lf 963865983540903982) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 140748629696550) (lf 1630279) (lf 1630279)) (node (lf 131407344877742) (lf 7674728341350577111096) (lf 131407344877742) (lf 131407344877742)) (lf 864790095440904244)))) (node (node (node (node (lf 1204363) (lf 1335368) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 98963563282484) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 1130533261996294212) (lf 57729796874309) (lf 57729796874309)) (node (lf 8389566549) (lf 1153030369411907652) (lf 8389566549) (lf 8389566549))) (node (node (lf 2885787659) (lf 9298113855443775946768) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 14227767374) (lf 61026049777679) (lf 61026049777679)) (node (lf 990909030104334484) (lf 130851011411976) (lf 990909030104334484) (lf 990909030104334484)) (lf 3514795)) (node (node (lf 79724123619464) (lf 7896071240443822080028) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 1130538755796418572) (lf 101717107859607) (lf 101717107859607)) (node (lf 2072797) (lf 9076626824669780443150) (lf 2072797) (lf 2072797)) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 9297978762848117375020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 15570526312) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 114362497499206) (lf 7047274535) (lf 7047274535)) (lf 774708756574732316))) (node (node (node (lf 10000343173) (lf 1335408) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360903) (lf 105565330604086) (lf 100617059360903) (lf 100617059360903)) (node (lf 13624713357) (lf 1130537660177088582) (lf 13624713357) (lf 13624713357)) (node (lf 7986667575) (lf 8707908146763358076998) (lf 7986667575) (lf 7986667575))) (node (node (lf 11610988683) (lf 783709902878392344) (lf 11610988683) (lf 11610988683)) (node (lf 4362444817) (lf 138553498501216) (lf 4362444817) (lf 4362444817)) (node (lf 999917328870719638) (lf 9002893888271801679880) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375389)) (node (node (lf 29139004497941) (lf 138548935098396) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543159) (lf 1130531059349127182) (lf 4362543159) (lf 4362543159)) (node (lf 140752589668572) (lf 134150351650836) (lf 140752589668572) (lf 140752589668572)) (lf 3342697)) (node (node (lf 101715094462613) (lf 11543363628) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 891802896575283236) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266164902) (lf 135255903092846) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1134996726899245086))) (node (node (node (lf 2617368583) (lf 774698305577123856) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279761125512) (lf 105560633049152) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 61028331806735) (lf 1099005862830047336) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852597305) (lf 1153056758496673872) (lf 7852597305) (lf 7852597305))) (node (node (lf 43432789794827) (lf 954846691403137048) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 1044920334828765192) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510157849) (lf 8781713103371979554824) (lf 6510157849) (lf 6510157849)) (lf 3211559)) (node (node (lf 117110136348821) (lf 105563719991326) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 1130531059751780372) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 91270471270436) (lf 1892547) (lf 1892547)) (lf 3473789)) (node (node (lf 10478020865789331144716) (lf 98967723868206) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 1130512369261789222) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 1153055656032239652) (lf 16980484331) (lf 16980484331)) (lf 810743601377476654))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 12885819456) (lf 7315234829) (lf 7315234829)) (node (lf 15034097808) (lf 8707502788712033533960) (lf 15034097808) (lf 15034097808)) (lf 9445872513899808129212)) (node (node (lf 783713206178758790) (lf 9297933718055750565916) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 738675560435449868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 90169483231246) (lf 2056395) (lf 2056395)) (lf 3473723)) (node (node (lf 100615582834835) (lf 7084333445201925619756) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056347) (lf 1130534358420930582) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 135251071254566) (lf 7852564517) (lf 7852564517)) (lf 9663963152)) (node (node (lf 999903581552459926) (lf 11677581358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 126458200121538) (lf 1130512370469748792) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407344877742) (lf 7674737348549831868472) (lf 131407344877742) (lf 131407344877742)) (lf 98966986162228))))) (node (node (node (node (node (lf 90117) (lf 12215148598) (lf 90117) (lf 90117)) (node (lf 352291) (lf 117659421818926) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 1130534360702631992) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194665) (lf 8781695115361749106744) (lf 7584194665) (lf 7584194665))) (node (node (lf 9740205143287027277830) (lf 105562780467216) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846771849111306380) (lf 639048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 7305586267904576503816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304157438144)) (node (node (lf 1140973577) (lf 783712104586002460) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424645268) (lf 891797947766325260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 127552879132686) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 100615582834823) (lf 783720900679024684) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575901) (lf 11006861348) (lf 4362575901) (lf 4362575901)) (node (lf 15638241445) (lf 130854232637496) (lf 15638241445) (lf 15638241445)) (lf 783715955561054232))) (node (node (node (lf 872488965) (lf 14228414548) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 12080234548) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094345) (lf 1107993270875504708) (lf 7047094345) (lf 7047094345)) (node (lf 139104664576181) (lf 1153035866970128452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624500363) (lf 138548129792016) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 138546787516494) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 8707601867903835865096) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 1204243) (lf 10469572636) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 10403037198) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338079) (lf 8707800029585975410702) (lf 6510338079) (lf 6510338079)) (lf 3244369)) (node (node (lf 1253401) (lf 7896071249239915102252) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 16375832692) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 127557308317776) (lf 6912794663) (lf 6912794663)) (lf 89620667564060))) (node (node (node (lf 13221601413) (lf 684626313432203280) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 116560447045686) (lf 15637733541) (lf 15637733541)) (node (lf 15906611397) (lf 1130531063778312272) (lf 15906611397) (lf 15906611397)) (node (lf 135805928128694) (lf 9003074066341757288518) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10537279629) (lf 864774696573861912) (lf 10537279629) (lf 10537279629)) (node (lf 1369155863667130384) (lf 10402988040) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 712789) (lf 8781541966586139164680) (lf 712789) (lf 712789)) (lf 3359007)) (node (node (lf 83418980840614172431630340) (lf 94568603549726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719541) (lf 1107970730014720014) (lf 106115288719541) (lf 106115288719541)) (node (lf 876645) (lf 90170020102166) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 101165338640532) (lf 963864885774172204) (lf 101165338640532) (lf 101165338640532)) (node (lf 141300197744825) (lf 1062939680268189732) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925227) (lf 7305658340891777351716) (lf 1925227) (lf 1925227)) (lf 810742501865848876))) (node (node (node (lf 9597689991) (lf 7084333429808762830864) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 1135012667535769664) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 1130537662727225452) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056435) (lf 1153055660595642472) (lf 2056435) (lf 2056435))) (node (node (lf 96216999387275) (lf 123155503644696) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 1098963530357309448) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (lf 3178801)) (node (node (lf 7822230218758660702340) (lf 86868935426078) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 738675561106538518) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 127554355527716) (lf 1990851) (lf 1990851)) (lf 774708755769425936)) (node (node (lf 990895282651873428) (lf 864786793483468846) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953868501719538221060) (lf 1130533259983028262) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676909) (lf 8560181054193896308774) (lf 15906676909) (lf 15906676909)) (lf 1008901984982138926)))) (node (node (node (node (lf 1204357) (lf 1135012670153392192) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 11677859886) (lf 1400995) (lf 1400995)) (node (lf 5436416071) (lf 140754334187576) (lf 5436416071) (lf 5436416071)) (node (lf 1990771) (lf 9076870042139403075640) (lf 1990771) (lf 1990771))) (node (node (lf 10268778631) (lf 79172353982480) (lf 10268778631) (lf 10268778631)) (node (lf 8707709974640019669132) (lf 117655261069384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 91268592222216) (lf 64327135043605) (lf 64327135043605)) (lf 3162371)) (node (node (lf 44531361882121) (lf 7896017197248293535772) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 1044920335097200652) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 17181032462) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 118208171532435) (lf 810742496161595436) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 12349300792) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 108864805060676) (lf 16443547845) (lf 16443547845)) (lf 107212584845336))) (node (node (node (lf 1409392645) (lf 1135024764781297750) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 117659824472116) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5302214667) (lf 1130517868967493702) (lf 5302214667) (lf 5302214667)) (node (lf 1135041812513980628) (lf 1153051260133146692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 80999653353768227677749252) (lf 85772107743256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 123159530176596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 8707610875103090622472) (lf 65426780905495) (lf 65426780905495)) (lf 3195149)) (node (node (lf 14161191059) (lf 954848890426392604) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 747682759824424974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 9003083042754686468110) (lf 15101321375) (lf 15101321375)) (lf 3490145)) (node (node (lf 1677910025) (lf 954857684640268332) (lf 1677910025) (lf 1677910025)) (node (lf 4362592287) (lf 16846340214) (lf 4362592287) (lf 4362592287)) (node (lf 15638257831) (lf 130857453863016) (lf 15638257831) (lf 15638257831)) (lf 774708756708950046))) (node (node (node (lf 7231862348606289805445) (lf 85771570872336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491657) (lf 123157516910646) (lf 12416491657) (lf 12416491657)) (node (lf 990906280788394124) (lf 1098992668690514000) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7986913385) (lf 8707908152260916215888) (lf 7986913385) (lf 7986913385))) (node (node (lf 11610988677) (lf 963853888912949272) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 1130494775062216712) (lf 12148170899) (lf 12148170899)) (node (lf 712729) (lf 8560226073697495678984) (lf 712729) (lf 712729)) (lf 3522847)) (node (node (lf 117110136283283) (lf 95668115193886) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719513) (lf 1130494775867523092) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 127553416003606) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 237595) (lf 123156845821996) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 1098968479434702884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 7305793448880598712356) (lf 15906726059) (lf 15906726059)) (lf 107213927022636))) (node (node (node (lf 10134610055) (lf 7895990169053459496976) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 116561118134336) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192777) (lf 1130538762373087342) (lf 62128917192777) (lf 62128917192777)) (node (lf 14020088513050675216444) (lf 1153056760509939822) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 96217938911371) (lf 711654508266242076) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 140747891343368) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827027) (lf 134149814779916) (lf 1827027) (lf 1827027)) (lf 3375413)) (node (node (lf 30238650343447) (lf 117658348077086) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564827) (lf 1130511268676403222) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 135250937036836) (lf 7315726437) (lf 7315726437)) (lf 864780748316999696)) (node (node (lf 10551816850382935736334) (lf 95665028399150) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15369674949) (lf 1130537658029604902) (lf 15369674949) (lf 15369674949)) (node (lf 62129856700463) (lf 1153051258119880742) (lf 62129856700463) (lf 62129856700463)) (lf 1135002774548742190)))) (node (node (node (node (lf 1204359) (lf 13086867528) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 9298023803242437673012) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4899528713) (lf 1130517868833275972) (lf 4899528713) (lf 4899528713)) (node (lf 16577880275) (lf 8707755023276515573828) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268844169) (lf 1134986279256702992) (lf 10268844169) (lf 10268844169)) (node (lf 3154436111) (lf 917576) (lf 3154436111) (lf 3154436111)) (node (lf 121510330671253) (lf 114358336749576) (lf 121510330671253) (lf 121510330671253)) (lf 3260675)) (node (node (lf 114908697059469) (lf 100066027552796) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 1098963530625744908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810645) (lf 7674593210272011567118) (lf 1810645) (lf 1810645)) (lf 3211591)) (node (node (lf 118209782210711) (lf 9297969755648862617644) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 13288824902) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 130855037943876) (lf 7449944167) (lf 7449944167)) (lf 1134996726496591896))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 138550545711156) (lf 11745419399) (lf 11745419399)) (node (lf 15906513099) (lf 1071965573368102982) (lf 15906513099) (lf 15906513099)) (node (lf 9298262528114529304756) (lf 8781587036667273412678) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9731940491) (lf 7822194189957278826520) (lf 9731940491) (lf 9731940491)) (node (lf 4362461201) (lf 14362214486) (lf 4362461201) (lf 4362461201)) (node (lf 135804653068439) (lf 7674728314962298044424) (lf 135804653068439) (lf 135804653068439)) (lf 3211535)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 936833944174329870) (lf 31339772813337) (lf 31339772813337)) (node (lf 141302345490641) (lf 101165002326036) (lf 141302345490641) (lf 141302345490641)) (lf 3178857)) (node (node (lf 3825410069) (lf 963864884029276204) (lf 3825410069) (lf 3825410069)) (node (lf 12953575607) (lf 828752501791981604) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 134156257230956) (lf 16577781959) (lf 16577781959)) (lf 89620801503262))) (node (node (node (lf 2617319431) (lf 6420241635954756255760) (lf 2617319431) (lf 2617319431)) (node (lf 101166211170440) (lf 105558351347776) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062970472298741900) (lf 1130533264412213352) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7986815033) (lf 1153051260938453072) (lf 7986815033) (lf 7986815033))) (node (node (lf 25840603766799) (lf 83570400542744) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 1130512367248523272) (lf 16308920467) (lf 16308920467)) (node (lf 696393) (lf 1153035862943596552) (lf 696393) (lf 696393)) (lf 3309861)) (node (node (lf 99516071190661) (lf 8265006123018195828766) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 891797948303196180) (lf 12416622745) (lf 12416622745)) (node (lf 1876131) (lf 7305658333195195957270) (lf 1876131) (lf 1876131)) (lf 3391869)) (node (node (lf 1269907) (lf 7896017207143898185774) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 882796796832153638) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 8707908128071660404772) (lf 68727060930605) (lf 68727060930605)) (lf 94568939651116))) (node (node (node (lf 13355901063) (lf 810727102998806544) (lf 13355901063) (lf 13355901063)) (node (lf 4094009381) (lf 9298167925027583557696) (lf 4094009381) (lf 4094009381)) (node (lf 12396716465226540187664) (lf 78074452492296) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 141304224719037)) (node (node (lf 783705509597364358) (lf 86871887822876) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 698140415009931276) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 8707754992490189996044) (lf 1728715) (lf 1728715)) (lf 3424567)) (node (node (lf 47832446984211) (lf 10604118046) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056371) (lf 1044920335768289302) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 114360350015526) (lf 7315693637) (lf 7315693637)) (lf 89619862257680)) (node (node (lf 86441664369572064459407374) (lf 1008901980485697582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 47834058006599) (lf 882806692436803640) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407344877742) (lf 8560172056890246201400) (lf 131407344877742) (lf 131407344877742)) (lf 107214463893556)))) (node (node (node (node (lf 1335435) (lf 589891) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 1135006070465953844) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 1071964473856475204) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389566517) (lf 8560226106682844512324) (lf 8389566517) (lf 8389566517))) (node (node (lf 80396297311661228071944203) (lf 116557896908816) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 117655261069390) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 134149546344456) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3547567)) (node (node (lf 936828446616682632) (lf 9298023790048298139676) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669479) (lf 140747891376140) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 1153022669206519822) (lf 1810589) (lf 1810589)) (lf 3408207)) (node (node (lf 7896026205551489900690) (lf 100067101294636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058205) (lf 16846225512) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 127556637229126) (lf 7449927751) (lf 7449927751)) (lf 783715955829489692))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 963870381587365942) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832771269) (lf 1107994370387132486) (lf 14832771269) (lf 14832771269)) (node (lf 135805995245751) (lf 8781695123058330501190) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86321394720901) (lf 7822203197156533583896) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583834157) (lf 16912449648) (lf 7583834157) (lf 7583834157)) (node (lf 1108007568553951382) (lf 1153029265873731592) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391773)) (node (node (lf 46731190542357) (lf 6420241643651337650206) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 1130533258372415502) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564942032) (lf 135249863294996) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195245)) (node (node (lf 101715094462601) (lf 954857686519414828) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 1130512369127571492) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 17181818990) (lf 1908841) (lf 1908841)) (lf 10940039198))) (node (node (node (lf 4764852231) (lf 774698305979777040) (lf 4764852231) (lf 4764852231)) (node (lf 127555698213000) (lf 1135012667535720512) (lf 127555698213000) (lf 127555698213000)) (node (lf 61028197523471) (lf 1130537662458789992) (lf 61028197523471) (lf 61028197523471)) (node (lf 958521) (lf 9003083092232709718120) (lf 958521) (lf 958521))) (node (node (lf 43433863667727) (lf 116558433779736) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412501) (lf 1130531058946473992) (lf 64324987412501) (lf 64324987412501)) (node (lf 794649) (lf 9003074032256896827400) (lf 794649) (lf 794649)) (lf 3227943)) (node (node (lf 117110136283269) (lf 86866653675550) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 1071941933398343700) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892515) (lf 101166076067876) (lf 1892515) (lf 1892515)) (lf 3506557)) (node (node (lf 10478164998020038606868) (lf 819750794525327406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 936839992360697894) (lf 1630403) (lf 1630403)) (node (lf 139104127639725) (lf 1153022670817132582) (lf 139104127639725) (lf 139104127639725)) (lf 819750800632234030))) (node (node (node (lf 40133852274697) (lf 100065222246416) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 9002650693891923230728) (lf 14430150867) (lf 14430150867)) (lf 9335178535360133824700)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 747682759690207244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 91268994875406) (lf 1663131) (lf 1663131)) (lf 3350935)) (node (node (lf 118207768879251) (lf 783720897994670124) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150015983770) (lf 1098963531296833558) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 17181229094) (lf 6778560549) (lf 6778560549)) (lf 10939924496)) (node (node (lf 999903581552459918) (lf 954858786031042606) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117661100425350) (lf 936849887965347896) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584211053) (lf 8707755016679445807160) (lf 7584211053) (lf 7584211053)) (lf 1135006073083625524))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107215269199936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 9298167915131978907694) (lf 417827) (lf 417827)) (node (lf 4899528773) (lf 1098979474550980664) (lf 4899528773) (lf 4899528773)) (node (lf 7584194641) (lf 9003056044246666379320) (lf 7584194641) (lf 7584194641))) (node (node (lf 9740205143287027277828) (lf 79170072281104) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1062952877763674276) (lf 1008922871206674504) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 7674521149379438624776) (lf 1744981) (lf 1744981)) (lf 141304157438144)) (node (node (lf 44531361898505) (lf 95667980976156) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1130512367516958732) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 129751902421006) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 118207768879239) (lf 95669054717996) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389140541) (lf 16845668388) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 134152767569976) (lf 16443613413) (lf 16443613413)) (lf 810737553325326360))) (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8265096207105371308084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416009) (lf 1130538759554515012) (lf 5436416009) (lf 5436416009)) (node (lf 139104664461525) (lf 8707908145663846449220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7453250302387237781643) (lf 7084252369413516525592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 917582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7986667591) (lf 7231871349203642138632) (lf 7986667591) (lf 7986667591)) (lf 3326217)) (node (node (lf 1543675923) (lf 963856087936253980) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 16845488142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 8781587005880947834894) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 13745439023113) (lf 9298023798844391161900) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 16846323828) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 130855843250256) (lf 16040927463) (lf 16040927463)) (lf 1134996726765027356))) (node (node (node (lf 11074183301) (lf 7822104113566684741648) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 963870383332311094) (lf 12416508041) (lf 12416508041)) (node (lf 14832672909) (lf 1130533262801600592) (lf 14832672909) (lf 14832672909)) (node (lf 1112522164304265398) (lf 1153051260267364422) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11611021453) (lf 7822284261949826400280) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 738675560167014408) (lf 1466419) (lf 1466419)) (node (lf 794711) (lf 9002902895471056437256) (lf 794711) (lf 794711)) (lf 3408159)) (node (node (lf 86321931657363) (lf 7895990176750040891422) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 698140415546802196) (lf 12416639157) (lf 12416639157)) (node (lf 876647) (lf 91269531746326) (lf 876647) (lf 876647)) (lf 3457393)) (node (node (lf 828746454143238280) (lf 117659287601196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197728441) (lf 1130533259848810532) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449976939) (lf 7305739405685070168100) (lf 7449976939) (lf 7449976939)) (lf 819749701120606252))) (node (node (node (lf 10134560903) (lf 783705504831881232) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 12885540928) (lf 11611234443) (lf 11611234443)) (node (lf 44535523123217) (lf 1099009161364930670) (lf 44535523123217) (lf 44535523123217)) (node (lf 2056427) (lf 1153052362329145452) (lf 2056427) (lf 2056427))) (node (node (lf 87420906365063) (lf 10201464856) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 1130537656016338952) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810635) (lf 90169349013516) (lf 1810635) (lf 1810635)) (lf 3211569)) (node (node (lf 7822230220957683957892) (lf 1134993975838097438) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 747682760361295894) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 129753378816036) (lf 1990819) (lf 1990819)) (lf 783715955024183312)) (node (node (lf 990895282651873420) (lf 9298023799943902789678) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940559313576148996) (lf 1071947981182058534) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484269) (lf 8707800042780114944038) (lf 16980484269) (lf 16980484269)) (lf 95665028186147)))) (node (node (node (node (lf 1335429) (lf 12886237248) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 138550143057966) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 891820488761327684) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986913395) (lf 1153052358839484472) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122371432581) (lf 9664266256) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 14362001480) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470319301) (lf 101164197019656) (lf 134704470319301) (lf 134704470319301)) (lf 3187075)) (node (node (lf 5435957261) (lf 9297969746852769595420) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1062934733606715404) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843421) (lf 6125057700878335901710) (lf 1843421) (lf 1843421)) (lf 3293509)) (node (node (lf 118209782145171) (lf 7896017206044386557996) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 16845832248) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 114362363281476) (lf 16443547813) (lf 16443547813)) (lf 954852741401444376))) (node (node (node (lf 2483134469) (lf 14362632278) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9298167918430513791028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925323) (lf 1044943975603830854) (lf 1925323) (lf 1925323)) (node (lf 1135041812513980596) (lf 1153052359644790852) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887652990688889487364) (lf 8264852997332330070040) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362461229) (lf 14227996756) (lf 4362461229) (lf 4362461229)) (node (lf 118211661586583) (lf 7305739390291907379208) (lf 118211661586583) (lf 118211661586583)) (lf 3244301)) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 882790748645785614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967038111) (lf 9076897040647423164430) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 3825410071) (lf 963864884029227052) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 2097307) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 134155988795496) (lf 16577847527) (lf 16577847527)) (lf 783715955963707422))) (node (node (node (lf 1105927) (lf 711647910793822224) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 1135007169977909302) (lf 15637880997) (lf 15637880997)) (node (lf 1062963874826322060) (lf 1130537660848177232) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 974965) (lf 9003056057440805912656) (lf 974965) (lf 974965))) (node (node (lf 11611119757) (lf 83570400493592) (lf 11611119757) (lf 11611119757)) (node (lf 16308936883) (lf 828747552714588168) (lf 16308936883) (lf 16308936883)) (node (lf 6510256201) (lf 8707800026287440527368) (lf 6510256201) (lf 6510256201)) (lf 3178789)) (node (node (lf 86321931657349) (lf 8264952079822667284510) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 828747553519894548) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 130851950936086) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 253979) (lf 11543642156) (lf 253979) (lf 253979)) (node (lf 140750441922748) (lf 1107975678689460260) (lf 140750441922748) (lf 140750441922748)) (node (lf 9224444023324234301610) (lf 8560172045895129923620) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94568939372588))) (node (node (node (lf 11208351879) (lf 783705507516235792) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 963875880890449984) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 140753461534830) (lf 53331750363153) (lf 53331750363153)) (node (lf 14020088513050138345532) (lf 1153056760912593012) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 96217938911367) (lf 8264852999531353325596) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573461) (lf 140754333794312) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 135249326424076) (lf 1827019) (lf 1827019)) (lf 3391797)) (node (node (lf 47830836387863) (lf 9298167906335885885470) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 891797948437413910) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 17181212708) (lf 7852597349) (lf 7852597349)) (lf 89619861930000)) (node (node (lf 10551960965571011592206) (lf 11677532206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14295801989) (lf 1107976778201088038) (lf 14295801989) (lf 14295801989)) (node (lf 110620845065368920025317422) (lf 9003083055948826001446) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 10939662408) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 105565196386356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1044942876092203076) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 8781541999571487998020) (lf 2007157) (lf 2007157))) (node (node (lf 684626317392527492) (lf 9664315408) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 16912449608) (lf 7449468967) (lf 7449468967)) (node (lf 134704470204565) (lf 127552476479496) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 114908697059465) (lf 864776895597117468) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 1130537656284774412) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353237) (lf 8781478919489890746382) (lf 16980353237) (lf 16980353237)) (lf 3227975)) (node (node (lf 118209782145159) (lf 98967589650476) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 16845946950) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 135253084520516) (lf 7986815079) (lf 7986815079)) (lf 10939990040))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (node (lf 12282290311) (lf 864791191529979958) (lf 12282290311) (lf 12282290311)) (node (lf 14027415693) (lf 1130534361642156102) (lf 14027415693) (lf 14027415693)) (node (lf 1135041811574325428) (lf 9002947965552190685254) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 95118293049483) (lf 8264916047727113371672) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834159) (lf 138552827412566) (lf 7583834159) (lf 7583834159)) (node (lf 135804116066455) (lf 8560172030501967134728) (lf 135804116066455) (lf 135804116066455)) (lf 3244303)) (node (node (lf 15944596496403) (lf 1134992876326748188) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825655861) (lf 1130517865209397262) (lf 3825655861) (lf 3825655861)) (node (lf 141302345474257) (lf 129752305074196) (lf 141302345474257) (lf 141302345474257)) (lf 3211625)) (node (node (lf 3825410057) (lf 1008900880974069804) (lf 3825410057) (lf 3825410057)) (node (lf 12953575599) (lf 882795697320525860) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 135255768875116) (lf 16577781927) (lf 16577781927)) (lf 954852741804097566))) (node (node (node (lf 4764803079) (lf 6641602564839673528336) (lf 4764803079) (lf 4764803079)) (node (lf 127555698213028) (lf 954868679756546112) (lf 127555698213028) (lf 127555698213028)) (node (lf 61028331806791) (lf 1071984265065775208) (lf 61028331806791) (lf 61028331806791)) (node (lf 974905) (lf 1153052360450097232) (lf 974905) (lf 974905))) (node (node (lf 43432789811215) (lf 10201186328) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 936833943771676680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 696345) (lf 9076842994153359736840) (lf 696345) (lf 696345)) (lf 3326245)) (node (node (lf 117108257235077) (lf 864777997390446622) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526425) (lf 936833944576983060) (lf 12953526425) (lf 12953526425)) (node (lf 1925351) (lf 7305739397988488773654) (lf 1925351) (lf 1925351)) (lf 3416479)) (node (node (lf 1269899) (lf 8264952088618760306734) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 1130511269750145062) (lf 581699) (lf 581699)) (node (lf 110016824881924623630630956) (lf 1153051257985663012) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 1135001675037114412))) (node (node (node (lf 13356032135) (lf 7822230214356251344912) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 123158187999296) (lf 3020201997) (lf 3020201997)) (node (lf 12396716473473078722576) (lf 6051171642093026263048) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 9445872513900345131228)) (node (node (lf 783713206245908618) (lf 774704902646890524) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859460757) (lf 10403020812) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 1153049057351761932) (lf 2056403) (lf 2056403)) (lf 3359035)) (node (node (lf 47832447049751) (lf 138549069316126) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 1130531059885998102) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 129753513033766) (lf 7315693605) (lf 7315693605)) (lf 107212048302096)) (node (node (lf 855771350710796430) (lf 95665028448302) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217785703672605851654) (lf 1130511270958104632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040935598) (lf 8707746009480191049784) (lf 16040935598) (lf 16040935598)) (lf 954862087988478004)))) (node (node (node (node (lf 1335443) (lf 1597512) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 12080185396) (lf 15369347237) (lf 15369347237)) (node (lf 7047028805) (lf 1130534361507938372) (lf 7047028805) (lf 7047028805)) (node (lf 7852433461) (lf 8707800059272789360708) (lf 7852433461) (lf 7852433461))) (node (node (lf 9597722763) (lf 117657408552976) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 14362001486) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098995421161226388) (lf 135249057988616) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178761)) (node (node (lf 114358941237388) (lf 105563585773596) (lf 114358941237388) (lf 114358941237388)) (node (lf 135802102669463) (lf 698139315632504846) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353181) (lf 7674737325460087685134) (lf 16980353181) (lf 16980353181)) (lf 3457359)) (node (node (lf 7896026202252887867526) (lf 864785691287486508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 15838961772) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 129755660517446) (lf 7449927719) (lf 7449927719)) (lf 810737553593761820))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 100063074910262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906513093) (lf 1130538759688732742) (lf 15906513093) (lf 15906513093)) (node (lf 135805189939383) (lf 9076843028238220197958) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95117487743109) (lf 95667712540696) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583670289) (lf 698134917183275016) (lf 7583670289) (lf 7583670289)) (node (lf 1108003719927611542) (lf 7674737322161552801800) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440925)) (node (node (lf 46732801155093) (lf 7084324430306089467934) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 1071941932995690510) (lf 4362543157) (lf 4362543157)) (node (lf 140752589668560) (lf 17181081620) (lf 140752589668560) (lf 140752589668560)) (lf 3244397)) (node (node (lf 101715094446217) (lf 9298113870836938735660) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 1044925283906158628) (lf 12819226783) (lf 12819226783)) (node (lf 7584161865) (lf 135256305746036) (lf 7584161865) (lf 7584161865)) (lf 10603749406))) (node (node (node (lf 2617434119) (lf 8264916043329066860560) (lf 2617434119) (lf 2617434119)) (node (lf 127555698196616) (lf 12885491776) (lf 127555698196616) (lf 127555698196616)) (node (lf 100948774286038799349235726) (lf 1108013062084804712) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 860217) (lf 9076870068527682142312) (lf 860217) (lf 860217))) (node (node (lf 81604190059559036492267526) (lf 117657945423896) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 1130533257969762312) (lf 31339638464533) (lf 31339638464533)) (node (lf 598041) (lf 1153051256106614792) (lf 598041) (lf 598041)) (lf 3309863)) (node (node (lf 6641530511650192507012) (lf 963857187447832606) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 1130534358286712852) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 107763145932836) (lf 1990891) (lf 1990891)) (lf 3539325)) (node (node (lf 10478164998020038606860) (lf 100067235512366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 1130517866820010022) (lf 1663171) (lf 1663171)) (node (lf 15906726061) (lf 7305793449980110340134) (lf 15906726061) (lf 15906726061)) (lf 864786796906020910))) (node (node (node (lf 9739988966106397196292) (lf 7822284257551779889168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 117653516173384) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 81372987424776) (lf 14295916691) (lf 14295916691)) (lf 141304224555201)) (node (node (lf 9346855575561) (lf 783712101901647900) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 828747552983023628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 107761669537806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375425)) (node (node (lf 87421443301511) (lf 783720898397323308) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 1107970730551590934) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 108863999754296) (lf 15906709733) (lf 15906709733)) (lf 9664225296)) (node (node (lf 8191210140077751713934) (lf 9298113871936450363438) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126457193447558) (lf 1130517868027969592) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913489) (lf 1153030368606601272) (lf 62129856913489) (lf 62129856913489)) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 954868685058244672) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 123156980039726) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 1130538758749208632) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161873) (lf 9076843020541638803512) (lf 7584161873) (lf 7584161873))) (node (node (lf 84122371432583) (lf 954842291477479440) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 1135023662652096584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852433477) (lf 8707538817509052563464) (lf 7852433477) (lf 7852433477)) (lf 17248813248)) (node (node (lf 5435957263) (lf 6715425576528734748700) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 936833944040112140) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 130851414065166) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 118209782161559) (lf 7084360466799689891884) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074909) (lf 11141341222) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 135252279214136) (lf 15906676933) (lf 15906676933)) (lf 819744752580083736))) (node (node (node (lf 2483101701) (lf 1008923975214694486) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 140750642962500) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104664461493) (lf 8781713136357328388164) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 702645109585575960) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 117661971955796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839052823) (lf 7305658325498614562824) (lf 5839052823) (lf 5839052823)) (lf 3457291)) (node (node (lf 10134659219) (lf 85769423798300) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 738675560569667598) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6375989279) (lf 1153035863346249742) (lf 6375989279) (lf 6375989279)) (lf 3375457)) (node (node (lf 1677910037) (lf 105564659515436) (lf 1677910037) (lf 1677910037)) (node (lf 4362592311) (lf 16509747227) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 135253889826896) (lf 16577798375) (lf 16577798375)) (lf 10940022812))) (node (node (node (lf 13221666949) (lf 684626315713904656) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 117659958689846) (lf 15637880999) (lf 15637880999)) (node (lf 15906414733) (lf 1071971070926241872) (lf 15906414733) (lf 15906414733)) (node (lf 135805122822326) (lf 9076870049835984470086) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 95118293049477) (lf 864774698855563288) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 1130493675550572552) (lf 3691421747) (lf 3691421747)) (node (lf 712777) (lf 9076689871766028861448) (lf 712777) (lf 712777)) (lf 3440927)) (node (node (lf 99516071190675) (lf 8264925058224903012382) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 738675560972320788) (lf 101717107974297) (lf 101717107974297)) (node (lf 843843) (lf 108861718052886) (lf 843843) (lf 843843)) (lf 3482023)) (node (node (lf 101165338640520) (lf 1008900882047959084) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115624304824) (lf 1071946881670430756) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040960235) (lf 8560118002699601379364) (lf 16040960235) (lf 16040960235)) (lf 864785697394393132))) (node (node (node (lf 11208302727) (lf 783705505234534416) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 954868681635692608) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192783) (lf 1130537662861443182) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072701) (lf 9076897093423981297774) (lf 2072701) (lf 2072701))) (node (node (lf 96216999387271) (lf 138548666662936) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 1107970729612066824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 114358605185036) (lf 2056413) (lf 2056413)) (lf 3244337)) (node (node (lf 7822230220957885309060) (lf 10603839518) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 1130504671606538262) (lf 1564851) (lf 1564851)) (node (lf 8929278100447367282850) (lf 130852890460196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 810737552788455440)) (node (node (lf 8117414155484147122316) (lf 105564793733166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 1130534359494672422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930598572) (lf 8781587019075087368230) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 95668451278894)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1130512371275055172) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 9076897063737167347768) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731907717) (lf 954842291477528592) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 15033172040) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 107761266884616) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 5435957257) (lf 98966515908636) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 1071941932861472780) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980386013) (lf 6789140487533087719438) (lf 16980386013) (lf 16980386013)) (lf 3342661)) (node (node (lf 100615985488007) (lf 8264952087519248678956) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107741) (lf 13154607172) (lf 8389107741) (lf 8389107741)) (node (lf 15369543845) (lf 127556503011396) (lf 15369543845) (lf 15369543845)) (lf 1008895936929988632))) (node (node (node (lf 4630618117) (lf 14362001475) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 123157382692916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663115) (lf 1130531063107223622) (lf 1663115) (lf 1663115)) (node (lf 1135041812513849524) (lf 8560226107782356140102) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 86321394720907) (lf 86871619387416) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485265) (lf 1008923971792142422) (lf 3154485265) (lf 3154485265)) (node (lf 135804116164759) (lf 7674674271766769500168) (lf 135804116164759) (lf 135804116164759)) (lf 3293453)) (node (node (lf 14161207443) (lf 963856089681149980) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 891797947900542990) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 82473304375316) (lf 1843297) (lf 1843297)) (lf 3539297)) (node (node (lf 31337759285257) (lf 94565516771372) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 2097403) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 135255500439656) (lf 16040911047) (lf 16040911047)) (lf 810737553727979550))) (node (node (node (lf 1006706695) (lf 711647911196475408) (lf 1006706695) (lf 1006706695)) (node (lf 15637717129) (lf 12214730806) (lf 15637717129) (lf 15637717129)) (node (lf 1062970472298791052) (lf 1107999867945271376) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7986913337) (lf 8781713142954398154832) (lf 7986913337) (lf 7986913337))) (node (node (lf 6346382602072256233604) (lf 1134990677303164952) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 882790748243132424) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 8781587002582412951560) (lf 794709) (lf 794709)) (lf 3195173)) (node (node (lf 99516339658901) (lf 819741998432305182) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 882790749048438804) (lf 12953526453) (lf 12953526453)) (node (lf 1990885) (lf 135249997512726) (lf 1990885) (lf 1990885)) (lf 3219847)) (node (node (lf 1286299) (lf 138550008840236) (lf 1286299) (lf 1286299)) (node (lf 140750441922744) (lf 140748495478820) (lf 140750441922744) (lf 140750441922744)) (node (lf 1941613) (lf 8560181053094384680996) (lf 1941613) (lf 1941613)) (lf 107213927071788))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (node (lf 3020251173) (lf 117660629778496) (lf 3020251173) (lf 3020251173)) (node (lf 62127843385361) (lf 1130538762775740532) (lf 62127843385361) (lf 62127843385361)) (lf 114852565098911132447113276)) (node (node (lf 6420178585566483398790) (lf 711654510547943452) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 698136016963354636) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 17181016076) (lf 2056415) (lf 2056415)) (lf 3424565)) (node (node (lf 47832447000599) (lf 123155906297886) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 1130512368188047382) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 107763280150566) (lf 7047258181) (lf 7047258181)) (lf 107212047974416)) (node (node (lf 10551960982613777399830) (lf 954858784151945262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 1130538757541249062) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040935654) (lf 7305793459875714990136) (lf 16040935654) (lf 16040935654)) (lf 819754099167117364)))) (node (node (node (node (lf 1597575) (lf 13087146056) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 954862082686779444) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436416069) (lf 1130531062973005892) (lf 5436416069) (lf 5436416069)) (node (lf 68727329415253) (lf 9002902928456405270596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1006739467) (lf 8265096187314162008080) (lf 1006739467) (lf 1006739467)) (node (lf 7449468943) (lf 116555749425230) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364932) (lf 129751499767816) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3482023)) (node (node (lf 114908697043081) (lf 7822284264148849655836) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505339063) (lf 1107970729880502284) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 9002839848374808018958) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 7084369473998944649260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980123837) (lf 13959913552) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 17181474884) (lf 7047274567) (lf 7047274567)) (lf 10201096216))) (node (node (node (lf 9463472261) (lf 138549404860528) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 9298023804341949300790) (lf 15503515783) (lf 15503515783)) (node (lf 15906463941) (lf 1098987171132375110) (lf 15906463941) (lf 15906463941)) (node (lf 2023543) (lf 1153035867104346182) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 94568200896536) (lf 10537246859) (lf 10537246859)) (node (lf 7583686673) (lf 15033303136) (lf 7583686673) (lf 7583686673)) (node (lf 1108007568553951430) (lf 8707745983091911983112) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277077)) (node (node (lf 29139004465171) (lf 10469900316) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558553) (lf 1044920335231418382) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709958095056) (lf 130851816718356) (lf 123709958095056) (lf 123709958095056)) (lf 3309929)) (node (node (lf 84122774184073) (lf 94565516820524) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 1130511269615927332) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 17181802604) (lf 15503777959) (lf 15503777959)) (lf 89620801781790))) (node (node (node (lf 1543626759) (lf 7084324422609508073488) (lf 1543626759) (lf 1543626759)) (node (lf 127554490237064) (lf 963875879145504832) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535523106831) (lf 1130534363923857512) (lf 44535523106831) (lf 44535523106831)) (node (lf 958569) (lf 1153055658985029712) (lf 958569) (lf 958569))) (node (node (lf 43433863553039) (lf 7896161310237346398232) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 1130517864806744072) (lf 1482805) (lf 1482805)) (node (lf 794697) (lf 1153049057083326472) (lf 794697) (lf 794697)) (lf 3162407)) (node (node (lf 117110136316053) (lf 9298023791147809767454) (lf 117110136316053) (lf 117110136316053)) (node (lf 864792845495992472) (lf 1044920335634071572) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990887) (lf 7674674279463350894614) (lf 1990887) (lf 1990887)) (lf 3441021)) (node (node (lf 1286173) (lf 810743597954924590) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 891803996086911014) (lf 614467) (lf 614467)) (node (lf 13429734148749317144620) (lf 1153052357497307172) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 11544059948))) (node (node (node (lf 7305658333200028598407) (lf 9297969740255699828752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 1135012667536048192) (lf 7315234853) (lf 7315234853)) (node (lf 15101206673) (lf 6124958618387998687240) (lf 15101206673) (lf 15101206673)) (lf 9445872513900345000124)) (node (node (lf 783713206245908614) (lf 7895981168451274506268) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322458773) (lf 16845471756) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1153051256375050252) (lf 1728667) (lf 1728667)) (lf 3391803)) (node (node (lf 87421443301523) (lf 6641611587432091074604) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 1071941933532561430) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 130853024677926) (lf 7852564549) (lf 7852564549)) (lf 1134996725959720976)) (node (node (lf 999886538786652302) (lf 1135002771931119662) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821732469624815622) (lf 891813891691561016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040902830) (lf 1153029269094957112) (lf 16040902830) (lf 16040902830)) (lf 963869287243235380)))) (node (node (node (node (lf 7158066364012550996100) (lf 639043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1008905279020580916) (lf 12148056197) (lf 12148056197)) (node (lf 4899512329) (lf 1098986071620747332) (lf 4899512329) (lf 4899512329)) (node (lf 68727329169461) (lf 8781587035567761784900) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476787339) (lf 123154966773776) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 1135030259721961550) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 17180983304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211529)) (node (node (lf 114358941237384) (lf 85767142047772) (lf 114358941237384) (lf 114358941237384)) (node (lf 135801968418983) (lf 698140415144149006) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 8560181040999756775438) (lf 6510338135) (lf 6510338135)) (lf 3178833)) (node (node (lf 7896026205551489900678) (lf 864785691690139692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 15973179502) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 135253218738246) (lf 7986798663) (lf 7986798663)) (lf 864780749122306076))) (node (node (node (lf 10000375941) (lf 6420151563962208682000) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 12214403126) (lf 12416508069) (lf 12416508069)) (node (lf 14027366541) (lf 140750777180230) (lf 14027366541) (lf 14027366541)) (node (lf 135805928259798) (lf 1153049061244076102) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731940485) (lf 98966247473176) (lf 9731940485) (lf 9731940485)) (node (lf 7583834129) (lf 698136016694919176) (lf 7583834129) (lf 7583834129)) (node (lf 1108007568553853078) (lf 8560181037701221892104) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077)) (node (node (lf 29139004465157) (lf 7895981169550786134046) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639449) (lf 1130534357884059662) (lf 3825639449) (lf 3825639449)) (node (lf 140752589652176) (lf 7305649324896429572116) (lf 140752589652176) (lf 140752589652176)) (lf 3162479)) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 1130531060825522212) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 17181868148) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 783720904101576748))) (node (node (node (lf 4764917767) (lf 774698308261478416) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 954868679756595264) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 1130538761970434152) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 1153052362060709992) (lf 1024123) (lf 1024123))) (node (node (lf 81605370723237347941498886) (lf 1008889886931681304) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325255864357) (lf 1071941932593037320) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 9076870015751124008968) (lf 778333) (lf 778333)) (lf 3326247)) (node (node (lf 7822122132367603810436) (lf 10603790366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548467) (lf 10403102742) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 108862657576996) (lf 1925315) (lf 1925315)) (lf 3383707)) (node (node (lf 846763051944411276) (lf 864786790799114286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1728707) (lf 1044926383417786406) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 7674728331454972461094) (lf 16980484325) (lf 16980484325)) (lf 95668450951214))) (node (node (node (lf 9740205138888510980100) (lf 8265006115321614434320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 7516831816) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 82472499068936) (lf 16309215443) (lf 16309215443)) (lf 17249042656)) (node (node (lf 1140973581) (lf 7822203199355556839452) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 882790748511567884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 108861181181966) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 100615985504407) (lf 7822203208151649861676) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575925) (lf 1130538756467507222) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645)) (lf 734172511369134104)) (node (node (lf 303139) (lf 116559910174766) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 1130531062167699512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211049) (lf 8707800052675719594040) (lf 7584211049) (lf 7584211049)) (lf 864791194952532022))))))
set_option maxRecDepth 524288 in
private def p24362 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ea7d6c60f0b16159a7d3c48907cd3a561ec8e948d470c3c7d344ab8b3e12ac1fb43ff8e4a1a8a196c5b300d20ffa195c32b06ce0cb2797c1ff1e5d3e9e1008fa69f571b6c35ac7490d693ea60058007032d3e9e2cc805d045d0fe61ed83f8860701bc1fe42ff86060d7c17f4fa58a163e8e29485369f43060429684ba9f3f054428b849a9a6716042e0419f836a06c4699419b833e004c0cd4f9d9b7e35b41718d3c8c6b049c0ae462f8c6a153c3174f9b8c3618745344f998d0214f27cbc58f04493e5624784fc9f27171c2f84f91813a033a7c7c60f0c593e36307858b0c593e2e1dc83249f13159400f4f878a9615342f847398df61ce210ac1ff005a09ec10a4f858c1e3b3a7c1c12702c53cfe04e80ee8c8f198434146438c86155c323474b8bca19fa29fc35b1e7e1d42097c1d1025e13f211ec2090b6a08f229ec53f09c214f2379c74b0de53e0631c88c09eff152c2f84f7d8c8218fc19184b89ef70c7425c41e5839e07927bcc52b0a6d3dde04e80f09eeb082c132801e9ea301547a84f739d060d540ae4f718b4a17ba7b7c309045d3db61da83c69ed70a3c2f94f698b460fd61ea83f49c1f195c32e8e0e9ecf16bc2f74f6587aa01841fb4f6385920dea7b0c2090b62159a6f1c05300aa378a7afc22f1ebb17dc34e4f41881e3d027adc5b10bdd21de14785f490eb3d6c43b861910e93d6e30d861d11313d6603f86cf8d9e3d5e3a7869e8dcf1d243734f558b7e08b47a9c5f70e653d3e3a686e29e833d047a7807e9ea30f541fa871180fe1c447a7c74d0d393d36009801901e13d2e3258c5095a7109c2068ad29e93098c1504f4787b23d1601e83ee9e87159c331861309f93d061ea82010dae1c44117863907ed3cfe3af86f49e7b0e0c1e043e587a60f9279dc74d0e213ce627484fb08953cde0ff82149e630a842f946698cbe19a2748c2330be50bae2d285c084fb161433885e70d0219fc1c9850d1e6214dc13e84ef09e217d476d8e911d9218b4175837a9e6b0f4c2b7841907c93cce35686d09e631a041c985f51db63a4476482630c5a0bc41414f2f85ba15c401882169e5b3cb408680ff1a013cb6671810719cd3cae31486769e53049c0af4e9987763a62793c1cd075e05ac0f74f25839a0ec406d81f08d23189431085668cf31cac396870083f307440fc43d18a3219e20b3c6610cee19e430785850acd05860b0800b02cd0f3e1e8835d079d1a3e00286910d1d100603983db096a16cc2004f238ae20852248c48d092213f2790c2d106f53c7e1ed85a907fd3c761ec82070092007a78dc47b09f91cfe3a6873e9e332cfc59e84fc8e1b1c943864f178e9e1b3a78ac2d706ad3c4e2d48f0e8dab04a41bd46958d2a1b52052c1d501493bc605080f08d873bc436143fb87b60fea787c3db07f93c1e2db82a28d970f6c787469b8d9614c434d872e8d933c1c361469788ba1a5c3644f118b8e17ba787c5b707f93c36104823c9e17049c0cb46bf8a221afa784c39f03c53c1e3af87269e0b05240aa801e9e0715743164f0184c60a9a0f1c51703c53bfe28984989dfb0f6c2004efb9de614c277cc3db0b6e1002777c1cf1ddd3bb638586ad8e921ab23a1c1cf1dd91ade3a186b68e7b1d2439e4ef78cc219e277ac74f0e111c7634687288d2f1a5c38e4ef38ea61ca2778c75f0ea13b9e0e78ee69ddf146c776c39503c93bae38687250da539f61c98ebc8ddf146c73e46bd8dde1d2c35e4ee78a3a3b9a774c1d103aa03c2773c3a303c93b9630d83890cd53a4e2e385e681ef143423b80f71d251d5e377874b0ead3a4e549888d057a3a4a771c5ad0bdd3b8613182a29dbf169c2e04edd8afe18b42ab85c09daf152c3204ecd8cae196c6bf4ebf9b0a19746d640f79d7e19f407b847715263b3476b8a1c9db7155c2ae85ee9db3152c2a685ee9daf3b5c44682bd13613b5e1c983c7070e072c1aa8a9511a2142475a813903b63b5634c875a9da7029c768c5cf1d793b3e2d686409d9b3afc1c880f7078e0d3c75f47458d2e1d12756c38b1d593b2e3a98eb49d930e4c1e34eb5870e3ad2763c355078d3b161a88e809d8703240f24ec1841608341bd4ebf94ba2a4c23b82bf11193af613182889d7710bc27e4eb986c20a8a75bc6610742179433d4e9d8cbe3a7275ac65f0a12186c33546e19d4a0f0235dc6ff0d1b1d5435d42618d1a1b84130476f84320e64141412f825e07e2376c7550dd90f761ee83df09f91db63b7876d003d3ace16382e69d630fb400f4eaf8266185424d4ead8a12174c3364eab85923aa6131839906f53a9e0e5850903b53a963a986fe9d470e6c0a78e749d43221406d884c9d3f0d340e34e9d8a1219aa74dc15703913a660e8817f03f13a5e2bf85c09d2b162c1f747318d9a17de3a686d681ef11dc44680f7057e2a4a2fac5f50aaa17da07bca9314ba0ed415b89ec81eb03d400880f68e071a6c38145498d1a1cc42a44e93924639f44d84e91876a1a02747c127003d07ee0e881fa9d1b11ec24d47538eaa1d4a745c6fd1d131d7c3614e87878e3a161af83269d070d3c740c391078d39fe1cc82849cfb073c06686bf873e079234cc6990d7d39ee2338e798a4214c273bc55d0a9a0e8c28e8e7503c619ec0a7863083c7073c0a881e29ceb073c0f14e738396140c1c181da9ce3073429183ab03dd39be2e6837509f9) (q (ReplayFast.packedGroup 6 0x115c2538a7c9ab31aac3854d11892a3a52686c06907f51ade7f08d608d6b10bc052412397722eec27e410180ca1ad40058d63033a0c140cc81e90d6e3c7c01b8d610492040481a8d1119e2370c0838d5882031adc12486b5011e01940058d63033a0c146e28f1f007200dc6b081011e4a356c68641019a2233c408081229ac7371403286b71e3e1ad46b18d609b8b019435b8f1f0d6a00f47958d609ab3025c02c82931ba51ade35b80650d6a002c0ce8199077600f401b81fb09c213b422546b79ab2358435a803d0d6e358e0468d63110a33e422b8d5e9ac7041c67c46b780ca1ada6adc1071109356603283fa9a1f3d4c7fb46b787f6358c6e784191b951ad635a86b704a2356a35bc0651ac21ad41fd8dcd2046025408e8d590d6e091468784571b891ade1fd8d610d6e40d622b8cf89b8f3fdc2b780330e6a3bd41f346b79b9e34446e186b70b3240342fb87330b7e3fdc2b58dcb088e37426acc06507f6408c04a80fb1ab209146878dc71b8a016c30385970e2b0fd438a86ab08e535661fd8d58a04706ec6ad4dcd80ca37346b048cb898a136c46550178b2e0fd2806c059202d40062cc822c9fef15bc2df4fbf8b5e3bf2792cf251f573efc7e446b58d6a35826e9c0dd1f5608a235ac6b500ca0fec67c8fe11abe115c1248d589b9b0fec7fb4d63881a100c6e64d5999f2357c6ac805b0b460a4c36fc6df1e4934fe30386051ba51ad632e8d628d670ee419341239a22370c69f8cf104020a4c02c802b012e037c35986b50db608a411683050a8e0674091868e9fef358c2068d5e9fc3102c6af4fc5815e007a7dacff90b460a4c36f4fad9db20baa7d3cedb20453df629581fa9eab16947884f4181be3eac11646df8e321b7c1164f2b882e102c6e546b78c0e373a002c6b700093c8e2c28fb49dcb16847a04ecd8b6a3df2761c5991ea93afe2b5900c9d5b166c7e2427d8b8e09f2737c6651cdd39de3328e768ebf3b3475f4755809e405a3a7c5fb20011d360298fc68e930f647d6474780c23f82255c3d509551cb60308ff68e5707fc79147258cc23caa0edc1cb03b507ae0e681ea83e307340f847238a363b0a337c65f0cdd084e0ff8212842307fc108421783fe085a0eec1cb03b907660e581d887c70f4c1f143e987a60fa20f9c1cd03e507be0e681ee83db07340f64229840208a21fbc3d507ed08b6100822c8457080411547178cbe3ab2382c65f1dc919ae32f866a8cdb197c33646fb883a3e9a360c7050d811be6396872a8d4b1bec35246f78e4a1c5a357c7250d5d026e3a3809a8d271d5434946f18ebe1bc2355c7490e451a9e3a786aa8d171d34345435b8df20d6a349c6f706b5026e353809a800b1a4c002468b8d1600127d9c6710b0a3eca7fcc5a300c2115c1fa4ff3839e3fca7eec05b1ff13f260308fc8865b0f6c1964f9788263f72181c3db06053da61038f96842b15d410a4f2580c23da21e8c66107a13b262938f248d7f0ed47644677839e1afa098c1d30261077e0e781de83c3073c0f041e7839e079a112c2070449173633285cc8ceb198433b44838cc219d216ac20d05a90f7e1ef848283ef07440fb41fd83a207f20fac1d103e919ee330867a9d3b0e3c74e4eb78a323ada819c36f06d20c9a818c47b096d40be0bb801e851b150c2f64287850e0d84146502d8b663c3a7d3c0331f4d40ae03490298b5e3c3a365c0690d953aae1dc8eaa8dbf1bec36f502789c612da812c42f089d408e2d6863e9eab080414a85ff1ea940867a985bea03f00240794fb99f7216fa7d3c3d30ade3e9a80dc3d520353be603a8ef89f2b04ac27e449389263e5214cc201053208b21f3c3d307cd08be100822e9f8b08047fc82991f8903f607e807e9f9f16147e7501d808e007a80dc4a707ed3ede1008fb6a0333ec419550178b323f1a80ac56f0b2617fc2df5013821201fa7b7c60f0b163dba808c5b50c7d1ce635287390b7d403e39c86a4a01b180c2df500b9eba01f2804c5130935401e2d483fd87b601a41fe50058b52400e1ed807507f91cee3a7873a8d631d3435847418e921d02800c2790ae63faa36bc6d705813d3e1008f4e8deb1d7c37a835a9fff16a46994ffd87320c027e3c2011f8d3fee18d86429ff3166c22d83f49fef0c1c7e444a18c1e190224ec49d09c612822cfc0610b3d0fbe1ec83ee9feb037c35a87149fe7145c0f04ff189e613b425b4f4f845a0b0c36bcf4f0dad3fbe1b082a09fdb0ecc192835f078d167e2cf8fbf010b08040424feb8b8a175a7f4c2f302c13f9e2ac855b003d3f9618a837a9fc70a3c0794fe187aa0c3c2558fc91f7f3efc38b4445888a10e427e4fdf830e071a7eec0550b3d3f6e2d485c0863f0c7c190837a9edf12541798630810b16847b74083810600040424fd987a600a41f34fd78b4a17ca7dacfb50ce2098c3b7862e9fab15f42e04fd38afa3f462d585c09f9f183c338862a9eaf1a3436247099eae1c227e6c2010b420c3c1174fcb8c1e18fa7e4c2010b4608ba7afc20103520c1c7af80829f8f0a4c1164fc58e2e3efc1164f29807e3ca22cfc3d50b3e12941fb4fc38946190a7e0cef50e253efe39286dc9f7b13b42244fbb8b5a19242ae85f89f733cec3994fb7852a08b27dac6711f67179c2ae862a9e8b0f4c2bb848707cd12fe1ed8f44897b12f427584be9f6301d43654faf88f6) (ReplayFast.packedGroup 6 0x1b342fb800f15f6182e0298fb6801f17142fd8af90aea008479b8f170e6a1b4c1ff86cd03fe0034007836306e2453c58585ab048e2bf48a88aff07a6454c2a4860b0ace15fc58982fb05be26428a9c59b1606416c57781b504dd454657e8af906c60dc40238af105f20b744ca514f8b2610a42df514589d213ec5e09137807a1142899c29701fe0b025e0d143226d2c365e09133161944de89b836306ea0a2427d81d306d613a40ea845107b2007c10482a3229245343e08bc1228a2c325e0c27504f22f028a6d14d052e0a4c5f2514d89f613c427484f71656452e14a8f18a29307540e880f8a28713ec0e984e903aa450a8a3cbd305262cb28a2cafb15de2be414982770f81450e78e8450a28307540e880f91dd20a3c07d9058a27f3d7403f513789f613a489b8450a27b0eac1e05137a26e13ec274844f03aa074c1ec801f0ac2156c78e836b2272095c89d912b0be544ee08a8ee8a273156c2a985c0a26f13ec0e984e903aa082400f83d908a144d6820872a8f83074c0ea87c10f7e007a899c27715f144c607d8ee88e4b14541ce8724a25f08c41a6825aa25b055c1a981c4a257082c10482a0a253140c85251119dce00fc88241918316064400f462785ee4442311c6230c4e159a893c5570a9618c2892c5030151448e1dd817f03e94486296818103ed447e296818103f144761dd818f03e9446e23485212233140c054871d0a6102a61c580a903b9445e2918958a22b08d419551138112047a882c51d220944462c68224a21f08cc12942a9869a08d412942a585520da41524ff382a23fca878c39b21e1443681982a2a217160c11251098a223a8a883c0c31dcd44161d18e74a2070e8c773844107a1440606181e0950f186c30e8a86a1db143c87650ff876a0a8a87ec5010e0943ee2408130a1f30ed476350f788ce22121adc3970cfa0d6a87ac3971ded43ce33f83ce923f119c48f50f1829e077a877c3b51d8943b633e8ef68c270bcc31643df8256184c1ef4f0b863201c478547578eae0b92875c50b213943a611882a2a1cf0b1c19a82e4a1cb16b42f850e38b1a162433d50e181863bba86fc5f51cbd43761d181e2a1b708e47c550d9811a04827fac3b31fe9435e3ae90a0a1ab0d241e350d384320b2c17c50d188ee143429b40b1817a02c400f50cf8432094a866c477018a179485750cb885e113c22590c98b0e0fba863c0c5024107ce1d7852502ea18e40f98313218b1bcc3634e81873e3a02861c4770a6d430623e81309d03144474050bf86aa022c0e350bd843242e485dc671050942e610c82faa16f0e4c84f50b588f612e2859c0c11dcd42c623b853ca15f350c2274a1782ae0bf2188c6190c36285a148c291062142b603180f8a157031414450a98a0a1c1274cc52b1d31429e1cb909ea1370ef484d50a58272076a851c5050c3219aa850c6191d3905660ac8e74a13f0ed41e6509d8a5214e284dc0e91ef942661aa83cea12f024c08c5095838e424e2d983fca1230e2438281390eb61a640ed4e8181820792714c3b306863a026a9c231054132062888742885714440f243cb80e60fea1adc3b306960f2a186c30d06b6018402f8c8086b70c34653805d19050c36028805300aa354a185c57b209d09ce2bf85811c5109be027810300f905ce0d7904d0d9e020a04dc1ff07aa1a7c34e8f170bee3cec79b8fc907ea0fdc139826f061a0c2c0b9835b0d1e10ac04d4e8f80d63a3a847c5a30459423682781091eb1422e01381091eb241ca844d023053e064c07c50878212020a842c5990ae2420e30385bea10301bc8144a3b891628ea83fcef520fb00a47dc507b872a0f1a83cc2dd0421419e2c79066a0ef1b3c10b50758a5a07ea308c61105a941ce2b8904ea00716c4801507187663b12837c6ff078141b62cb8415004e15c4832506b80520202834c5710b2617fc820904e81fb008c02780fca0cf01241f750658e7201fa7dcc56f07c917f62c985fd08aa3ee2688c0471a213ede2ce8fb6a0c716743a6505f85be417a830c0731e25417e2bc8216a0bb15ec1f2410b8b36008c08584551ea1416e2d48302a0b301fc82bcf5d0459407e08a901f01294156303840d0b7d414e34586a9015941462018f249f733ee41fa4fe380c6044404e8fe2a09f00b413a8f36a09b00cc825c2dd042d412602e8307045d411e27084baa08b055c746504382f604c2820cf170e6a16fa81fc4eb0a6d40f601a857b207a0b743878695042d40f624483e691132224420816d109940ee1c983c720730da41445037829e0e6c28d8e74a06b00d42b885bf1a1f1cd477a83e488a71664687444d889a139422946df8b46018414a84550dbd3f8e2d180610bee3f8c11647158b2e103438a5023853e16c4786501b80be406a7fac34b078d3f861d983c89f97016c7ee82971fe93f0616482f89f6b04c400f4eed8ae6025c0178279015a3bb41f24163892e058a7a9c51b14f93d0635880dc8907143c2414f2b86c2079218ac31503393c9602c8fb49a1f40343038d0e9e3f14342244dd38b8e1d226e7c14b026137360178f34947715dc1f3494f929e25740b58a3a929f05bc0b6894e9b8b05bc1fb4dc38ade3b0a67cc2931e8129f61ca8e748d6f0edc0fa410199f2343435b810114fa35826b1c5a71f951ade68686b69ab73f041fb4d4389da14da53ecd431abe))) (q (ReplayFast.packedGroup 6 0x1a3e56f8fd5158a16442d585a915922b4414a806106161cc411641618d1e05826f1c413083e3032636c02700462be20b0c00f087a04dc5858ad9182a008c0848161177a0c2c2bd86d307fe31b484680fd00a62cdc5868bde98db10248148c2c82c32b642c481611e2216442d785b11bc62f7c03f869d228217dc3a68b368e2301543888f968d1f3d54007416183aa074c78e902902c20bac56c416182c210241758c2c82c30bac60a4137801e058409b868f087a40a46368421082a3ac2636cad1080e2b3a347c13702c2074c0ea87e91e3a1a3c55e8ac515aa09d40169073081a1b4456886ad21021ba455f468f8852058209bc16103a6075409b868f1e3a1fa63f48421084e30423f4cad508322b3a347c13702c207540e88429157a2b7c5628ad50bfe09d4839810d0da21b9c89982c1157e0a3c09080ee826f058400781370fd2108420a8c6d13ae2e7c347843d0bfe2ed4596827520e6450c89949d7887a30323f4c13702c2003c55e8adf158a17fc13a90730da21b9c8998abf0d1e2b44203843d159d04de0b081d303aa3c7409b841d159d04de0ea81d31e3a081c210841515fe306c60685ff07b6007c09b868f86ea0dac0ea81d101f23c1c1814137808a2d3c084802318360dd40e7836b054e2cb404b804f052e1fa448187e5043e275c09b81390d1e1a7c03e4fcba02a3f745964f4581f20462758d029181931b621e8afe98cb3bd47dc4c3f981a2f345da4c3789f6074c27481d5184f3c742254c09a29e3fda602c10f02122c1a5e7c10915e92f3602a906c979701fc02a8b9296f701847614b1b812e03fc309c45b1f950c762d68f1082c3003c1ba81d306c607540b0831d157a2b3c2c38f1d05062b148348adf0b8e195c5718aeb0ce2179a18ec00f06ea074c1b181d50cba195c32886131e3a0a0c58d831d162630145e5908b20d2014c0278c6517d22d0418d902296372c5c5e6908b20d2014c0278c6917da2c345a1431d83aa074c78e83d9063a3f3c58d8bcf211641a40298c6c863b07540e98f1d092a2dec6048b1b179e0c748ab907296f719c45bd431d83a607440d181ab03622d1418e819696f7161c1ec81d303aa179c2b08eb08c2713a427b8bf3183e309c3098c2282c3003c1f0865d0cae19440b084e909ee2b345718aeb15ce184e2c28fcf0c1e19c4309849882c3003c32886570cba00a47a281610e0e3bd42fb8f3b0e6a405461f8ff721122dec61b80551dfa132c0404c379fd230da8a8d1510b6216b45f6515198d216d45f24b7b96f616bc2d98c68a113014c11682b700fd30fe007865d1e8a058477a8735202a194432b83e109d213dc2c885970b3230fc24b8b7b1fd313c427b8c3b17ae183c7664c3f801e2dec61f4f45a0fe1a7a785cf6b04593bf602a83f696f713c427b81d51dfa2dec5f684bb18d22c5c84480fd16852dee2008f11161e45445bb4161805215bc1f086fb07ce3d142428b8b02c20424843807f03462dec02981cf17d23fa45a44b7b82c2042403f8055210e06ac0d181d303aa082411f8b7b16a6012c8ae4b7b839e07445bd4161839e2bc458982f302c2068c0dc808100a22bca5bdcf0b02c20bcc5bd515f808a05928aec3db003d31b62c2860f1f9e31b45f8915b8b8e3d8261fcc3b187e3f3c61b51518356421a7c4c31b0c81158e0e981d50ac63e22832c0551fcf06d40404eed83a607547f34bc1854603e25abc6cf00f9003e0078b9c8e9f01440d2807c8dd3025c07f80ac801f2f0400786e915851ce65c984071731003e0078af4815701540ea81d101f20a7c57d85a32281003e0078bc1004204248a8874f00aa02ac09a8b3722920a3c14f8bdf0b4608b48a086d908123c5c60a821500922ef209ac0550c0615ac20a859720c902ae02a83d5021209e401080970e723bb460a8049008e2ef45ab81ff042a1b3436886d30d161ab41ff80ab026a01f2776c10908123bb239cc6030ad610542cb873901f91d3e0109029021209e4616860322b61a7c36c86e505820a3c3a7804716a64524597900d04de2f5c0d281af0b623c345b6831917ed456e2b584fb03a613c427484f703aa3bd478b821502463c74606842107c9456621390811859455e36983ff210d455620984251851454e2d28d32a2a3003c2d284fb09d234cc228513787ca44c6384807e961b07540e8829f01f11d3e27d84e908a11ba627d84e9226d003e1ba836b001e0a9c1478bc103aa07443749151004244c42fd874f157a00f401d8aff161a2be42b982c11e6e450e78b86e48e9f17ec13c82c10dca1cec78b874f042a450c024803d1589450e567803b176944c627d84e9226e2b7a374c37506d6003c15182a7051e2f040109143161a1ba42ba8f370da21b9c89882c10c0617ec62a8b0f0b56416c6198055211a10246998c1aa2630dd41b59131054d454607d80f097670c647d44b478b6e0c0a374c02109f613c427484f7161a2be45e381090bf6454416086e50dd21cec1ff874f176a011c5a38b6300fa01548a94b6383a607440d181af034a2ecc5b18319032d003e8a1800f1701454e1818122a2a316442db85ab17722ef402a856b082a41928a7d00f00fd003e0079143173e2c342fd82150da21b9c89981d503a203e45915145a2920462007d14506c60dd41448bc122862e7c58684e909e213ec27b8e6f00422be455e85751e6e) (q (ReplayFast.packedGroup 6 0x1a2e14981a9060e09bc7ae82288a8f00fc067420183a607541048075003d05c67ac8f3681bb080435885f7045a08a406e854702e21a2a40bc4571725201620791588fe735641f247e98ad616fa3e7c06d01f11f363f48c0918211f2e6238fb717b51e2e284838f0cd91db674583c08e7f087436bc45908ae30ca347c5090cd9087627d84f109d213dc5998f1908aa2cba0a1d073026f450c16040ab852a1b5c7db4005800a050a017c00f15ea03fc0848b2300c62b0a007c00f015604dc21e837506c60dac0178283043a086c10c85dd040e093c1258eed0ac6159c1ed868f078e1ce40e981d50eda1fcc4028b8b01260cec3c5468f801e02ac09b843d06c60dd4017828304363bb410e82070ac617742b383db0496093c1b583c70e72205c15f8804805f003c0558137087a074c1b581d5005e081c2c4803b0482093c112801f07b61a3c7418739100a0ae43e5468f87b610f40e981d50d1e1ce43b6468f86ea0dac08a8b2305423a0c39c8b8705261a3a017c00f026e10f45c780ab026e2bd40178b8104ea0c2c36886ad0dd21cfa367c0350af61b3c185473fa2762c8a39cc739171d1b3e77583e48d4f41cc2b89040826f02ac09b82090d4d08466068455183504de1088161042204dc8408b92851b13ec27884e909ee2c0c13a8122842304dc1ba8c37172e02ac007836b05420844367914d0e3e1cfc01682750f9241cc36886d30d5a1c341468dcd228d0a363748b2f007a0a323e4cb3705262f7a39fcbb105262c9a38fc5c71fad1b3e108836b06ea0a8409b8363186e0a0c367855b0f7e09d47878bb88d9f02ac353cf390abb074c0ea83d9007a007a108c13701562c0c108828d9dda3c3a108c4fb09d200f42254137826e0d8c1ba8c3705062e5c05584fb09d22bd422581d303aa00f400f840b0f9209d45c0416186ea0dac42f413789f613a41ec844a81570dd41b581d503a205844c880ab15aa30a46028211188e04dc1518bdb01f20a5408d8b3308b6219a09bc16101562b544c88c2900aa0a346028b07026e1a9c0e981d504121b3c6b08275048e2fec39f871f003e0f6460884090ab91c7e02a871f008e1024608473f97f62d54564872196ae41e238fc27500fe423434f857b1e2e304483c8ae28d9f058409b899104861a9a16ec5a31ea10a360e981d518da3c7424540ab801e04dc0b089910d4e074c0ea80ab157a0b745628f1d159e3d545688403005e04340ea81d115be180422a859b16362bac55f87210e3e03e477a873f051e0a341f242dd86c60dd4107828301562af413a800f026e05844c886a70afa0b7456082eb15a2074c0ea8adf08aa1f343e7901d1e710b761b18375041e0a0c55e8275021a2644568813702c21a9c1b581d503a204cc1088adf0c02115442d82dd1782046a108c00f026e05844c88f550d4d02ae0b0899122aa0584602813713221a9c1088b0300aa074c0ea86cf15f23c742458aff00fe1a7c3508ef50d560f945758541161e3d4422b80ab15dd1b3e02a800f0afa009c03f86a10d562bac1758b0e8423058427d84e908962b3456c83d906c60dd4107828302c230140e981d50422007c090876284230d8c1ba820f0506008c0b08c051322073c02383ed10b223d44d5811b169a2d4c09d814101061b3c1084b4d804607540e880550216423403f85410d3e3c5c10880f9228205045a48b5b0462408a56cc161026e2644353800f09f613c427484f7169a048c2be810b15b12d360b08c3695d7180422a8472959b09d40b0800f026e2644353857d159a042c61b8ad985d62f1a566c27509f6074c27481d5184e2ee2353c4fb03a613a40ea8b0b0d4e09d456646a796162b646208c2d180a13ec0e984e903aa1a9c566cc2717791c2638483e28d4f0154207802303aa0744085807f211a315434f85410d4e1ba459b914101f20a7c5ef4991826e3c4c5cc4371836a2d3216ecac106c60dc41238acd05f20b744c84ae780fe3d747db4ae3808e2d52564cb55035e2fea4e8c05320163eda0b0c1371732003c1ba83630afa058414185c104363bb2440cafb17ca2f5c58d8b2a90bf0a8c8a4448b804600a457f4161801e10f42458bcf02c2003c2be837506d6217c7e882a290c70d8c1b583c690bf0584007843d091615f442f914522920d8c1b589d110ca3f6c6f1485fa292046442bc86310be215c158888090bf0ab415a885e90c7214c431886c93a3453412383c692ef3c0c2f348638576218a347c97b13d60aec4ef45c38b363d422aec57b2119122e0b08adf157a0dd41b5848b15920a8c2ce9149157e025c07f805919f2116c7898ad089170584007857d157a1a3c2f385c303aa074c2b0855f003e122c567897703aa074c007857d0bce15842af801f0aba090c0258aeb1e46056c3164977805e45241218abf158a025c07f82750af6185e8278f330159122e5678adf06ea0dac2458617157e0a9c14b89768c2f416c568859b048e090c5668ae30aee00bc1e9836306e22b1417d81ff04ea0b7c82789930d9a1b4c2a4870d0c2e0fa24bbcae306c60dc41218247158a2b3417d827505be25da245cacf15c615dc56f837506c60dac274837109ee2b24151829522922afc02c89d1008a0934560849f05fa122c56649d195922b1482787311f6d1a3e567868f049a2b34575867115c63f542d3864f15cd122e24582e113a1) (ReplayFast.packedGroup 6 0xc662238b9c834b2e740038043007e010405f81a51dea3ee46068233176a043c108c6071799069610881d303a21a7c389807f0102040c0d18b930b2e0fdc2518ee903322c740d28b1e842307540e8805500a6013c5eb8b2f053e03ba085c6950e55000e0388003173a043c0858441188d042e5ce8233005240542b78d0e80ef2e742208c28800701c40e981cf03a201dc001810b1866084480a856f0e6a1cdc77a83ff07ce01fc0418485009a01440d18b6d032e0c645fb81af1e522d4a108c2111739042e5ce80550b2e3d4403f869f07fe3bd439b831d1f72042a18ecb9d08aa4054119c441088e3042001c209173a074c0ea80010042000c0148025021617fc108861301fa01b400f83d9187e2d3c1408627183e11042b685fd182108462238c0c8217111c60d40fd888e2cb206fc1131dd101de03b8071173e16640298b9d052a17fc7db8ec30db6150c2b787410bda11042238211182101de0388079173a2f5c5f280550bfe2f345d885890502010412d822505e211045f48bdb0ada17f2038cb9d001e00bc026885b00e201b406f8aeb00ee2bec5eb8be50046042c03f8bdb07fe1cdc21e8ad480ef003c038806d01be2e7442d8aeb01fa01ac026802f0b3208cc2458023004a2c0c5798077161e2bc45bd8f5f0ada2bf47b78b128467003c026802f00fe1a742fb9001052a003c026802f00fe1a7c1ba836b00da0a8c03c8b9d03a203d4090843d20fe306a07ec00f009a00bc5858bdf18aa008c57340df90b62e745758071173a171c007806b00da216c026802f01fa037c5818bd716da008c03f869d0bee4004351828f21ca30ea06fc02f001e013442d807100da01ac5ce85c701be03f4119831d00ed08ce011807f0d3e1a742fb8f3b04662d9443b900084672e742e384ab0466400414790e520fe10f461142338bd22e748a88f1081fb30b45858bdf16e6008c2d1874700fe317434e885f21c9037e5ce85c7001e01c4035806d10b603f411980df185a2f7c5b9874721ca317206fc85b00e203f4007806b009a00bc06f86dd07fe1bdc03f802316062bcc2cb901a81bf216c03880fd04662e742e3800f00d601b47c990e501be2f5c5b686a31875037e007807100d601b4026802f01bd08ce007806d009a0a3c0738233185a2f5c1fa90008467003c026802f04662c2c5ef80230b464162119c00f009a00bc119860711150fd6007804d005e1b741ff807f00462bd2119cb0717b6008c89f900081fb201462084151851037e5ce80770046037c56f8bdf16e61d1c62e40df882a01fc34e8f3b01be2d945b88ee516f9037e2c8901a80ef2c2c5798afb162e10543a3407190b6003c026802f173a01c46168b2f1606025c57180fd0d3a17dc358900d17ae01dc06f828f052e30cc2d88f9280ef2cbc5818b9d15c603f434e85f7201a2f5c55f8b03165e2e7461986d7185201dc21089d680ef2e7407e83ff0e6e40544eb4071973a08cc42d800f009a00bc03b84150b2e1c441fa802300fe3d4434f869d07fe3bd479d8737159a01c410e8b3d087a3f2a038c04d00e22c7c2558b430b2e2e742c480170bd2171c3a48f6115a24152566c00f00e22e7422b845b0e922afc5bb47498b2e01341fb84a3002a12ac7dc8acd044e45445ce8c11188e313c2e38749189619647fd8bfa959b089c8a88b9d087a3c4460d43f58b2e10545ce8aef159a1a7c34e8ef51e760fd422b8b07087a122c7dc8afe8e2310545ce87110916008c5778afb1e4a10f4583471186d60dd4150800f082a01340178b9d09f613c427484f700fe1a742fb8b1b16563edc78c8711168616b47c94b1b882a003c026802f00fe1a742fb836b06ea0a8420a900d0bea220203bc00f009a00bc5ce8b0b166e008c56f807f0d3a17dc03b8b7300e22f7c3a6c5a30e9901de59b8b0b001e216c03c8169163601da5a6c28f1f252c6e5ce8adf163631542d88af99e222e72119c85b001e01340178b9d06ea0dac6368aeb00fe1a7c78b8b4d15f208cc1504b4d985a0a343958bb895f3003c03c8257046e00bc0268c6d173a216c575807f0d3a3cec57c8b4d15b22f3484585ff161d2d367c98b9c95f3003c03c8257046e01c4017804d18da2e7442d8aeb00fe1a7479d869f1e2e00545de8b0b166e2dcc185908d163612ac60a857918aa31746e98c5895d72bac20a8adf95be103c6204aeb985a2b8e213842113ae30a256fc415081210f460a4ad9964e3f745e34acf88b63d4242dc00f00f201d412b836b001e01bc1ba8075054201345ce885b158a10f45678ad9167a2cdc5958dc316592b66566869d07fe17dc39b8ad50eaa418c62a4ad597be2f9480a8bd2959f2e7421e8429083e305242dc079001e01d41b5806f06ea0a84017811b10b610a42128c4090b701bc0398075009a2b3c5858b73166e2f7c3e4885a959f013403a807300de0374567914d10c903765998b71160e2f6c5668023012e0a4c06e4acf802a2e742e38589002e16bc2b3806f00e601d40268607159e2cac58f8aef0b32008c03f869d07fe17dc39b86a30b7e2d0c568c56d0c1e2d02567c075159a1a742fb900d170d2b3607e8af495933bec3364ac58b8e16bc2f94ac197b60a4c5994abf8b623c4255ec187038526ae088800e9323001c01b800e91eb074c0ea855f0ac2007a42fc28f0bee08b242dc02301fa025c06ec0dd0d39)))) (q (q (ReplayFast.packedGroup 6 0x17dc7db87cb020e2caa091cc11020e2cb2085cd61020e2c9a00bc0350af63cda001cb9d002e000c6f1843d22a9037e0e880f510ce1cfc10e845b185103765ed8b2b08b22f92021c2950fd9000e5ce80df0005005e5ce80030afa3f6c5ce8003002e05840218173001e00bc026807f0d3a17dc06e806d17ae3edc7aa8c3281bb13c402184e909f613dc5ce8003002e10f4606817316060584017800f009a01fc34f8f170616048c34e85f7063a30cc7db824317ad005e0218017172500861ba836b1e61005e00b8021173a0f6c1008447058608cc77480fb034a2e3c1ed820103aa074c00f8207021600a403f869d0bee3edc84080dc84670f6c01082010466014c0278b2a84670dac1ed802104020dd415081d503a60b0c00f820711ea005c0018b9d088e16a42f982328587005c0018b9d088e0f6c010820106ea0dac026807300de0b0c15082e3229a08cc140824d07c200a403f869f0d3a3bd42fb83e307ca0c6c24285411f6608b45f843e196d22f4c60d8bf30b3a3d7a18dc02907ca15042bb822d17d10b8e2d48f9284670b0c06e823318221f2c014913e81bb2f1c06e8c1a846718040858fb70db61b7435583ff08e601fc22c80291659042e5d88bd301bb009c898905c802f010c010800f005e042c026801718520804039806f01b9042e79c80031ffe003c026802f0086000c5ce8b031eaa008c03f869d0d4217dc355804d186618047db847317ae01b439f40438042000c0e981cf0086008c012810b18da2bc41268afd05c6059417b823285c7000c085804300460094578848b18da093457e84950467196c589410b973a042c0214161887a11042454043973a08cc22083e1046601541f88021000605841218043058601fc34e8f3b15b20b8c10e873f1fba311a171c05500fe1a7c77a8b9d1ea2166c223905d1835010e121820903a607540e8806d1eee007c07d83d90086015403f869f1dea304482e8d6082c301541ba836b03a20a8c17180f501f601fc34e85f702c10b8e17183f105863d4410e873f06362f6a161c10f05850f8600185a515f10dc60e781d50bca033a18ec5a50b8e0dd41b58f310b4a171c748800e85c7166c2d18be484672e740018f5500aa00bc03f869d0bee15f41198fd107e222048a6908e84670154017807f0d3a17dc007806d02c32e7c7db8b8680e30f947758f3680432e740018fd30041010e5cf84550b8500861198071173a000c7aa8007001e010c5e98bd7081200845f281610b362cac0818ace846701c45ce800304660b8c7aa82270042001c0b0831b165e2ccc36f8b3c8637014c113810300fe1a742fb8f3b1f6e1f2c7fc8c3285c7001c220800e8467001c0078043088208cc204841b185108ce606840f182103f62bd904c81bf16a47ea4071800e3c4c001cb9d00e2000c5cc8427084208ca03bc2070082007a001c003173101d622b8f50800701c45ce8077000600a4119400380e201dc00182331739000e03b800300e22e7403a80df009a01bc220831b17b5037e03a8077000601c45ce80fd01be2f6c02982e281bf0dd41b58ac501be0a82171c59905c50c6e5998103227e1d52171cb9d06ea0dac5629141054103f603a856f07c201dc07e807082e711045ce40fd82e6453407e804f05c60c66081807e85c71a741ff85f70e6e400456a40fd965603f40298ec282e701e40688ee901fa03ec08985930bfe2f6c02987cc80eb01dc00183db00e201d4100803f02e603ec08182e31dd22c72171d00300ea040c07e85930bfe12246e342c382062cca0b9c07100060f6c1008041007e16dc2b78b9d06e205cc80a8f1116b505ce0b9869f1dea1bea0b9c1b1010503f627d84f109d213dc78c80df188d01de001807100ee03f40038043007e010418c810f0c0e0b8c586831d0ade0dc480a8ff7178e2d6c2ca817318d2300418d823d051e1bec385870f0dce1a9434a82c30106085c1df81a31e290dc600381d10e6a1cdc77a8f1707fe0f9c03f808300a2068c1fa8b4517660dc21fac3f516c50c760e88bb5169e15c460d85930b7e1cd439b8f1707fe3cbc041874f17e6068c5d98b6885c7181c021810f008200fc1ed8b9d0a862ed45a78b2d0ae2013c03f869f07fe3c5c39b82170b7e0b8c2ca8593183e308c18e8c1a8a87181c0878f3503a21c3c77a86a50e6a01fc0418ff7009e01440d18595163e2d0c1918fa887eb04f410b431d8b8e183c2c28f608633043c03880fd007e01dc18c807f0106014c0d88b48863301c407e8041007e010c006807700060ffc39b8319063a0ffc39b869f1dea0f6c5ce8bd315aa2d2430385c70b5e28ec7fb8be90b2a16145f6860f0acd0c761ff873721090c665da8bb10ade181c2cc85be81fb01dc00183db00e22e740e981d50402111c0878319063a01fc34f869d1dea17dc79a8bb517a6081c3aa801f00de03f218ec1d303aa0134029801f040e2ec218cc07100ee043c00183db04020c645ce84470d3e0ffc77a87371e6a42145e9431980fe06960298b8680ef000c1ed807100f22e740108029004e00941008447176a2d3c2c48281044a0bbc12d400380e22e740018077021700a42238b8e80ef2e740e781d5034a0c6403b80fb0882033c18e826d05021c3c0858d6080ef0c645ce807700aa01fc34f8ef5063b3ee41194319821e0c6434f8bca86333bd418c8f35171d) (q (ReplayFast.packedGroup 6 0xedc1c983cc85cf238c09c82e696e7142484842e7870e2ae417386bd1d4d2db65b689ca96e30cd45254b6d857a2ada5b4c3b521a92d9632185b896c72c7c0ec4b5f8b52159a56cc85f156d0eee1dd8ad896b70c6c1b7837096af3b2c37f8b55867a0f025a9c33114950b861c782e0969f0b3c1b8497784620edc74345858b0a25da173ca4b11c60b1c30d813905cd2d2611c82a0968b1b043ae87048d871b0c38242e18d1a1d4c75382e11d392d0e1c385070282076a59ec6ff166f0e9c1e04b2d871e1424346875316592cce30d8738965f152c3164b2d851a3b4c3364b2b82ea149418990c503dd2c9e2bf862c963f1af41734b1d808200fc17c4b1b8c722ac258bc2a7054601b47bb4ad1873a18a428a867a950b137426a8a84935720fc1a789ab15a22c4e4e582b914e92b465688b0f87223db2586c269016e1ad2585c5850bcd2c1e105820905452c0e078912a95ff3a24525896f15f62a8257ec5890bcd15562aa85e695f70ebc3454af98a263c6a57ac00701e52bce3078ed70c552bc624084fc95df095412e80671e19271e4e38a0695d7146433d4ae78b123a4a571c52d03f92b7e7528e9c90d704ec4354ad98a5a064c0fe4ad195a20abc5034ad58b6a19024e3c2b7055e271a39cc7390be52b464d589ca959f0edc7624acd8d0e1c9235dc6bb07812b0e28383830276076a560c06300ce0a824d5c9ab107d2afe0c190da93570e644d5834f078e0d3c1cc836706d242f41e742e98cc20e64174828509d20bc433d455f8ab2157c2f74a3b89da02d405249ab8eea26ac53a49d7871e3a9a4d5c34f21e5264616483248eab0e3c284875491eb07e403581fa919718ac17d4889806e0252440c5a70c8121ae1c78ea70d82435a42fc5eb1541216e37886b8907f1dd453a4817876a3a0a409c25d04aa019c11e481182d60c4a402c3a7066e0f023f4c3850cd51f863418d888c8f191c5d747df82ae0bfa3e6c219050d0f761a38abc82cf0f740b347cb87561a2a3e4c4e309e611423bac2bf156d1d56336874f9daa0a323a4c17d205d1d1e1d881f08e83074c1658ea88e7f14241c7873903b51bee07686fa8e733b5474e472383f6027435047139d1607c2388c3a90756251a0c8c19103f11c2e1b7836105f51bee075801e8daf051c00f412f83f204bc0ce46b1871a14242f98ed50cd90ba61cc82e88d571db479346a183f207ec34ac06b01e5006600c819c8d17035429381f085d30a14174837a8c4f0e9c3704613875607c2308c39f019a0a220f5c16b03d505661cd81588bfb13cc22445f38a1202a22f6c7170a123b5405445e9829e0e6c0f345c384c60a12091c4070245166e029868a8b2b16643f4457780a63f9a2b1c41320c9150e28790cc8a2f10342fe44ab8b2e4152229c41908a50aa604582a8892b039c889448b870e429218ac399217104b609683148913135c465447380b23f1a130c20304c10a361c7828c88b700d482e445580c2423a139c57d04e500ce0198a3a82b3145c0ac405f80be12aa221c3b71ef910de3288e0e87eb073c39142ed872a078a0b0c58902c1042e176810a87c70e5c876404980923da21f0c3b7223d0f46295853886e308c47c5436b81863fca18ec39b03c5001604b802b000905b6292816d03dd0c6e1dc8d5285c705fc1dd832485870e14851428d8a12077210ec51b03c908062f283d082c301041408224825310dc22184fc824700a42b785970246020434f869d1dea3cec1f384c31df9048e2cb80290ade13542658d5b07cd042e09486108203014c80040df806a15ec1f3407783a6075403b40dda04208b2010c06b01f1000e0018021158500be1aa825280430084017804d80c626aa017cb9d004200bc0448991001e3bb422084471e1e0134614841718190136202840b182100be0108991173a074c0ea8089001e11045918b97005e007c1ed8817043900be591836b041244ac3ef8293170d0086010800f005e0dac033837500c60a8406e804d00d213c427b806509722e740e887c901be0404045888882032d941498b1e81bf1ce421e84231581037603484f109ee019425c886510d6022c264883e809b0084007806909e213dc03284b9173a3d54127800f00d2018c1b5806706ea0a84017914d02c22194435886707e60a32010c991173a073c27884f703aa11040678123088e09b40108eed009a01a4033806300ca12e408080dd0e72169406f40dd83aa073c067826d00e2042a010cb9d132207540e780cf0bc6111c091837108820b0c0108563012a03741ed820104aa0d4c3168ba30cae2e6206ecb9d03aa073c06785dd04da048c39c80dd177a3054038c57b00e100864c88b9d03aa073c06785dd04da1104026806900ce018c01080de85872e744c881d5039e033c2f185c0846705ac5af421d83a607544088813003d069675088648247073c0ea8281019d042e6068c1117a63c9459640dd839e0754067826d03a63bb406e801f024615bc0388d610c0e1dd4774810a8247304430387751dd2048a06ecee901b901c601a807081bb08241b5912b004203748a687e081bb1cfc10e80dd1852311c0308eac82e7168c03085f71e150586017837506c6214c127828281bf05845ce81cf03aa033c14080de82c313ec27884e909ee2f9460d8c471866414478c40dfa29a0dd41b582a301be042c09180170d9a) (ReplayFast.packedGroup 6 0x167e27784f50c6e0c242cf84bb04562dbc14a8fbf16f10fde02e90490d4608b47db8c03180e0a3c87240338482092c4f587351dea0fdc2c8859900663aa21fbceb10bee198c7658163045e0c145a583f70b662e3625a864887ef3cec2fb8fb7045e0c14116828f0c86199425183f71da52d2e1258b8d1d6217dc0428baa82c709045c4403384820f6c01d86650cc6139c27a82071d4e159c5ea858d04422fac0198b4b036e049c0b14ecb9d8e10047654ed3a1ca30d2765c241172a01845c44ec784963a82334c6150b9e19a2758c24f0482092c39989eb17353ab62a5863e9d4f1994331820707b2163c2b34bf987b62f845ff866506ee13e4331837909de0db42738373040e163c379856718be0c9c2d783090546315c14a89da93d7199427c837909de139c10389eb07b62fe42c786f31d412fe63328bf917ea40547b38c0297f30f6c33284f90cc60de427784e7040e2fe437985670b5e3a9c329c65318493a9e80a865318d52ff6630901518312fe62c4858d17f2166432c8bea97f33afc32c8c6293d727ac753865d0cc22fe45fa856f09562ff460580f70cfd3aa62cb859917b13a9e3328663040e0f642c785670b5a3a8632e8bd18ca2301a4f5c37706da0a8c4f5865d180527ae2ff8bd1052a27aa5e8c65d17a11fce2b7856d184111d62b987f308e93a462d184730e62005a33ac3970ce9037603080dc9d1b09dc79b4e8780b20a4c06ec59901b938661c685d31591383e291850114a9378e06a8469179d332619c8b36997714ac1db81f88dd332ec6f18cc88d5b11cc37486ad0db538061828fc89bc7107c70c4cbb880a104c65d4dd3818611326e7c0630129373601190129b8f009c03f4dc380a601fa6c4c5a31ec935de16f8e2091bf14a485a48d991b2237c26688cc9ab7144c24b4d599ac2395c16f8e009aa703141434d0f9dd60fa20c8c3b7032119d633e867499f3142c7464ce7872e19f41e64ce386a243ca50bc2c9068e285a639c3931fe931c6297868698db177c312867a96ab0dfc5aa4c698a5e31763438200824701540914563804e158a5a7c34d169d316628583d098ab0e1c894437586ea000c2e783630511026e030809a989f0e6485e4ac98a022b2235dc3830d750b4e0e982d298970ea41d389dc988f0bec68882f898830e3433546bb8d760772600c147180130fe1d5816c98770eac79e474781a61d1a008c011000e033a364c6c90a6130de29186b90d1a3a2439481f1020e14c25f9cbf318e6042467144d989b6135c46844d189b213425fdcbfb18e6043c6804c33873a19ea616c2af134d30a61598c2785722612611c36706ba0bea422c2071089307e28e867a9837135c60d4c0588fa301260dc4db108113462688840982b0e0c0ee484584160a1226cc4d9099a2112608c5cf000530062408c0091fb135c47e4c0d830e2642604c57f0b060bea534c50109fe29a2553c4c5099e2a9a5fbc20717ed087e291869b03d9012e10f804a94af135c52b40bf817e007a602c2cb1b9d3006165904297f7040c0838c928daf00fc36b4bf78412094a5f9c10301fe31c25f8c38307020e1447c48d789b6235a5f6c1bd03763ed2364c6c903dd1c4e1d5871291af131426788d697cb2f94673810919252f96086810f18e12f7e035806d13212f6e034811e97af0a5c1498d7697a7155c2a5862a9197081c10688ca843b030c10e48cb8aca154c46542c385860e143704bcf8a460eac52ac5310d9207c2443c4db110d231626b84cf14a9221e26788c489a313444434019802200625e5c013000e05925e3c3ab12dd1a3e1a583ce8abf0e3c3468753051a1a3c053855e8dd718743754239830608e419546c7875e1b1a5e0c57d1d251dd62c6862c8b871dd42e18a2c8eeb186c3ba4bbd8b1208925dcc049044a1624224414d818e05340ef4af580122bd25c5c1bb03f103c6004800701e12dc62e0825496db0d4c10f809104a52cae1d78b2a83c3146c0a681e0969f05e45a74a25830a018c0e341918a5a06423bac61914490b163ba82c483c303240f0466d870a19b2408c47b1dfd1bce2d98f428d8f1b1c3798810938f0ebc5254811858e0ccc408466f871219ba162ca75058a42dc5c542c5858a0e5484f89c68b8f3a4c2e38f7e96c708fc14142e584360b92581c01b002a2c0a5abc3a106f50b8e118834d05c52c7e1c38b5685230a4437a4aff8c3636fa554c1411a711bae1c38b1f168503be00d801501dd0c4e19983128d7b3bfc7c6849a8873144c27e8439093d170e30e8aa88abf173c14342e78d7a122a172c0cb05050b1641f8b8b16da0b14499839305ce25dc52589ab145e2dc416383870bca3adc2e18615041e0b9457f86ea858b2e2c5b68393076a0b9c33089ab145e24cc13181d10abe43e41bd8b7111c60b1409c83870bca3adc1448615014e2d8a173c9ab145e0e4c49990f911c625dc525833305cd2ed611883b91dc12ece23c8da8960f0ef42ad85610bde2c1a169c66305a60dea5d8c55b0ac217ba4bbc39316d1157e1c981d1076a098c330837b1d8208c41a4831b12ee0b3c77080eb01da16b42af8f11003e086c2e14ba38cfe42da5cfc3b321a908061d08200973b2d0c76a90a8972f0cec35d848a971f081c104825495b32b645034b8b940e0adc55b4b1f82822c7a5c3c21b01960a1a5bec3b71d8d0ca6167832896ef))) (q (q (ReplayFast.packedGroup 6 0x102c6cd46498a1614da2dcc3cf078e0e5c33f45b58ae212aa2cfc50f0ce903de07b85388b2b0e3c370878a8b2330d42528c6a8b1f014c055416f8b32043c303816e89ab0424029905887cf19941bb836d0bde17d42d882a086f3016c22b9016861312945f742f780aa00940d7808085df198c2da8f8885132a0c2f58a9284432b4c56b84151855058622b810710cd020e273844a80bf0a5c4c1403381063ec45ca805f0066020c11f859115d9017e2098083048608fc02f8bff02c2163432d8c5a82c3020c121823f00be2ffc02a83f10cc613bc27a8161182e088462d864f1d9a317a110c0290106090c11f8bff0cc619843ba862b05ee12145ac81af0e1202020b0c083048608fc5ff8ea70b6a195462f405f8cba020c02f8ea70b6a08fc5e8405f810608fc5b38123036a088461084150b2e01540b0805f1df9058638c86f70d4a1cdc04090871d7e00945808c1916a20bdc0b0405f8946020c20a805f16d6194c33185b50646192202fc4a30cc6017c8088c248443020c11f82210cb22fd2110c083047e088420a907c844310542cb86630e0e3cec77e864b0cb2128c8088c0681072e24019808315d2088432b8ae484430bbc184408386120bbc57480830bee1ccc110841505122fac36e83ff00a6373433286610fe60de43258b1507ce318a1bccae9010617dc3998221082a014c18482891d862fac36e83ff1b9a1bdc6c484a306f2135432185ad068a2ff40b08b1089ab19943308db516320f9e1408afc86f319942f783c918d50a261848ae901061b741ff85f70e66088420a82ef0dee362425180531b9a2fac574828915d20c241a28b6f0c8615b432584ab1b6a10f462842898b2a0a24255856d162a05846314289988a05845844221810617dc39986dd07fe1b6477a8ae90b320c24331866105120f9c34a858f07b2199427c837909de139c10382210ada30e4379865118dd0a2614483e785de1fcc029859f005210841f384d51101167e32b8c208513198c3308695087a0ddc1b284e709ea419c21f849b05122e32110c221084e420a110c66509f20de427784e7185631343798f4a8107014c57483090106109c210841505de167c1108b05181e3edc2dc4b0587b21664029822f060a198c1038fb7160a2dfc7678c390c9630f2582c66509f20de427784e718ce30d4379864b18d5167e8068fb70b3e165460785b996fe30722cac5950091167e6248c2b21022cd22cac37706ca167a041c3090cc6198434a8ba506122ba404180530b721cdc1ff87351dea1fcc0808fb70b3208bc18286610c962cfc0148fd91b86187430c82b30b2916e63f980531f6e1664117830502020a3c2df8b050c962cfc0148101056e0ad46e1869f1dea16e47ec4b3f8cc630947678c1c960b17d463345b98cc2187430c859594f60d3c51942ef8cc6198434a408380a62ba42cc83091f6e16e45828c490c0e043c04182f105de319c5ae856d004a05be2df900f1b85020e0298fb7201a2cfc2c783d90b3208bc182866509f20de427784e7040e300c63586f3186a302c6e680831622058463085950e663cec6c4816f16f201ac5fc4c0b8d3a3cec7e18d889807014c7db86630cc2192c6014bf980a6058404e8c611e3a1654093873716ba0ffc012807e96df0bc4631844716292c16574887702011a5617887748b73014c7db8ae9201a3a9c080828f0b721cdc1ff8dcd17f216bc2d68c0b166230f458286a30226027434a8b6e98173a9c574859900a63edc2dc87330e6e0ffc6e68bf90b5a3cec1178d89087e18e458c4bf9887e2c422dcc0531f6e3a9c5748309049a2fac2dc85ad17f1300e3ba8c668b732fac0298fb71d4e2fe42d785b897f310f46304beb8c0616522dccea702020a3c2fa85b8971b0bbc0244b7f8cca0ddc1b685af16bf420479840ab8bf602aa574c309049a2e6a2cfc43f087a0a221e4c6630c7e1904251830515d10c26184803304b50c261848b6706da0dcc5a585a70b4a0c9c2cf836506da16441e48a3f067229722cfc37306da0c9c103858316be104c2cf8c3c9697160c2e04ae99f563622184cb4b16ce00cc56d85830b822b2c1bb836d06e6169c2d2832715d20a8c1848ae096bf199433183db16bd2dd62d4825a96cf16446054b4b806616ec12d4b218cca3d9a440c42120d5167e1bb836d05462f6461a830986120a544ee459186ca0db42c4c661078e1a02042c663110100ce120824b00660214849837306da0c9427784f50972190a1fbc4bb1a190c1e20e8423182502167638084806700cc12584011d420212019c033010a08ae2088b9482c7058c2068419181d058e6158407182502161278b9a8067093c0198163010a30ba0b1c033049e3ac42fb824117c23cec03084551f9236247db828f060a2d2c2518fbb18ad0216019824f1d6217dc1258bff04822f840b18b750cc608ac59c829300b211cc11480850b220c145c68c5e8457093c120824b00662fe41ed8eb10bee2ffc5f0866506ee13e41bc84ef06da139c10390810546315c2ce829504560c1c18486f318bd0c1e62b8c1709ce13d42c4858d18a6316c24b84870bf627ea0b1c66500ba41241838fb70b2208a47b58c5680673ac42fb824b048219941b6837300660c940b18599201a0fdc33184ef09ea2d9c59080630b3e2dfc4f58b6f097201843248fb70b5a2de24f5c5b30605) (ReplayFast.packedGroup 6 0x174761416180be2c8403884ef09ea424c0b0816303760fda0b1c37706da2c84151816300d222240198b8915ee2e1459283731435058e034901e82c317fc3018c61083a10f460e4083845601c402f865100662eac5c480830ae215bc2b58bb7087a2f12041cb9507922dec2d68ba080e30bbc3288baa80bf199433080710106058c02f40dd97162e845cd906915ed017e108824502c202140388b8b01060ddc1b6805f051e0a8c15090811362112413b8c5318622f8c2b8860701b9017e042807104222e2c0d28161007a020c11081fd060e017c18882931e4a25ec13b8c308623041c5f08bd90c0e016c22b871480bf3c3c18885af00be0a245f341fd967609dc4d841a582c202141088b8b06ee13bc1b6806700ca018c0fe82a101122c94183810703490c1e6218c4517ba15c43018e8682c3021403882111716020c1bb84ef06da0c1c033806900ca018c21381fd05420224225829308b2112413b8161186111664be885301aa24ea225c44b16710c1e0428071060e0842225cb35081a2cc2213cbe117b210345ee43078c9e2e2c041837706da09141838c4318a62f8413b86050622420462b82a3150d0c466218c530c0a09dc5f0837706da2ce4150829313050c1e122830708462f72183cb8b048a00f4041837706da0c44150902900bf0c1c02f8373130627d45e4827708b22cea1b9c4f909de139c27a82932295017e2248c4900be2cd2188c37706da4204151822184420c42183c6070c063112110c4ef06da04442c8421180e2020c0428033084e084418382211ac234fc5df8373158d0886110844a889f165c34a444b9886314c56d8c2f021e15d40b8c40f02e1088611089b08423020c332866102c600cc224844b021e113c5e28c53042230c2227c44b021e00cc13b8605177e2eec2b580550a2e1c545e484571652095c33285b1053e17e2225c033158e09dc56e4427810a109a224cb791889109e01983e79f62095a1b9c427135d0c4627c84e7089d0c1e04186650cc2058e2c385e6810700cc1bb83650506111c5ae4071810a2e6c224803307ce358460980711892164c2ff8307206901c660980331ac21994330808315ae1084038826d0b8e2c2c1478c4d08b61c1c2fb810102c501c6210803300e235820b1c64b0621020e041836d0cc217d41b9855322563a4c840826d02c601c2041c4f901050f9e27c84e70c0e2e4420c8acb15c22054225837396fe0f9c1ec803706e613d4088809d17da02525bfc06307cd2b865d08b8b0b2610643039034959702145c884190c0e19944d68acb16fe3d6c5704b7f80662dfc5634acb95962e2e0198b849597043c04289ad0c0e2f347d88b94935b00cc12b4591812a2e2c79f444989ce13e4224431198a20bbc5ee42ab8c0615cc01a8277226902161238baf006619941bb836506da139c33084f5010a16a44d6905b1a661a042e08e97092e0aac1a782510afa0a145658311083e16425afc053015516460198bd5176e30742c88c18959700cc5658ac715c2164456e49ad8b522d7a2c8c277052a17ec4c14309852a167402990571b8d02ae13b80aa810b19947b88baf010a2e54128866109ce13bc1b283770cca00cc5ef859106da0a8c27a84b705120c241f9459180660ddc1b2828509ea13bc25b8ae10b222f2420989ac87e72a7450185eb15650c261f989f9052a0c22144c28913d92f260198bc904ee31825efc57d0cfe179c14184410a6d021627784f5010a3dec3318ba58b4e18fa543c2951305222608b8888943703fc0a143118cc218bc5d28a870622286a5a4c4691cf12c761d583830a0630dc0ee437188f6125a03bc26306360ee41bd8371000601ac2e7807705091d061ec83b904c60b24755874103aa0dd458e801f17be2d222eac2770ba9301e1b7836105f1050e13a8142817f0f6405980be98070f6405d8fc480ef0f6403b800e8e1300a4384807e8cf30cf433c4bff870633225fec093225d2fe62f28ad097eb03a41de8f0087b714b41ed4bef876a3b825f5c0c105052f460dd84bc971b0e547fa4b7f8b2640d25bcc03304ee35825aec37716b92dbe1a086ba96230e445884b6b87262df21edc0e907b52d9e001860317312d76019828496b3220412286be96a30e2c13c81dc967f00cc1bb836505092cae61f8e8b227919e633c83c0893f144c24f4291858e0a4258ccea52279079e28d80c303cd2c561d181e696230d0c7f04b098a364402582c2c7066a18e45954b018a2a1262576c3f31b4120161c28804864b0b241a183b306492ba637785e695cb14a425c4ad3876e41d250bc6610d0122061da8f4890cf14ac2888538903b09dc00b47f384ee3a423a2c29f01e51cde1de911e8e63138473a4719882610a420f8e108def10142088cb48de7107465f46c98a460ebc36445518cfe36a21edc3bd03f50f6640e83db07b215443798d8b0822363a379c81d080a20742a883db083a366a2acc73120bd15462ac85510b81175e2eb89d68dc30d1c60646098e8a18222ebced50f15151630a81330e7d11ce0538754835311cc2a285d680a301440d4422f8bee3cec6e2822e82e3015401381708d2b15c42df41a9804e06a404045d58aea1cec78b85d50426199c16b862c8ceb0e5484f46598c52285a254c6591a8e12a46cf4659894e12946a746538aea3a32327c64f1b4610446cc464f8846)) (q (ReplayFast.packedGroup 6 0x1d9e15c88890ecd1f4e2848383040e0f043cd85950d761bfc13c855f108d1f161d283ab223e1eea145c7a7051620ea3e1c55f0d891f062ad85530412081c1a68b708ec30e6431f4691857e1d8209dc69102761cfa3dfc20d040e3ff23d5c209041600bc5d882a2851720e415d828b0c7d1e5623b8a868c7f083410382fb85f6151417c428b87321f5a13dc7a704f615942ad863f10760a2c104820d040e0cbc1a0833d064e1e543d587fc85171424105820706021f5c3df868d0ea60a343c58705014e173c14587fc8f7f0e0c104820d0dfe44f41e087bb074a3a64193879516e60d143fe430187060ae43bd83010dfe44f41e087bb0752426c3f643018d1a1d4c14682790f1509ee2b2855b0c7e1e9c1c1820d040e20ec41688030f7e14241d3863917fe1aec2ca879b0dfe185430d868d0ffa275c099830107321f5c13d8d6a8f7f0ce440147b18d0231623b8c77721421dc2145c39905151eae1ae82f902ae232a3d2c385067a2c6438246fb8df633a43d1c27904ee33923d0c5010fd11e6e56f83c08f331e043d3878d87060f0437f868d0f2a2b0c411411b8a46140c1e086bb0dfa1c040538e890df207c429880d108be046a3c0c3ab074e1ec23b1c8270fee20ac280861b0fd11d1e0998cf88e8b082410583bd0e891c563c18c550f3505062e08256827704ec0a0878c827704ec3d087f48a7f147458a433b8676234c3b182bb0ee50cee3b58809057a1f1a199c3330fde1ffc19d8786805f00bc3df87dd05761f9a017c02f0f8e0ad43e9402f855a0ac4404400f801e0ed43eb87ed055e1dec017879509ba2062017c093005d13a6291874684bf05ac6a8408384be14fa007c05f001e082c106839706f613a400185cf0cf6156c74b800f041608341cb837b01062d9c3e940838f02000a007c5530aca020c3cc8815001e1eac1c88395078a1f0431687d90f4a1c546a088530272222c3d147a58fb2210c3d285d315951f061aa88148f57003c041820b041a0dec3c0c207046709dc5c0400f902a082c00a801d041a003c1a88e2907221e043e2837b03a21eac0cb8232801f20543cc85530412003410580150aca08343e1837b001e2b6c316811105421f044238be905262d023e1c5530aca0e5431688470fb20d543e147d9801a00740de815c8f4b081c3fd87d90f49205689c8b8e8fb304e456e479981061e6440a83cf072a0e442a9800d003a1594103802f1ee618b43ec884704ee35b23ecc2071bb21f646a04add84ee34c240ac79907991f6613b88148f33020c105820d0f320dec3cc83c7040e073c2a9800d003a15945c082771d0600bc7b988470c5a1f0e40a8d388daf1b5c348c61b0d211e661e28bf68e8b03a4150408380063b043cc83950722154c006801d0aca020c1e28f730f8618b43a240838ac20824006820b0aca081c00d8b8f15ba2c9c04180cf022236046b28d751b660a8468282df05261f623e1c3950722003400e83c51ee62bdc3fd87c315c21d5257bc5530aca18b41038f9c8f330e541c88209001a00741038b030f861e64129802f1ee62bdc3c04b03872a0e442a98209001a00742b2820704a600bc1e28f730c5a1d145708b028e8b081c3a24b038eaa1e4c57b87fa95c315842a9820715c12bde2b085530272179c69a4ae18bce1bea017c209040e00ba56ec561010615941038ce91b02359437d8b270f860b7c6d94adb801a005400d81cf019e003a56bc20b041a0e4c4228c1106f52b2e3fc861b106d1d9e3bb861b0ecd2b1e2f283a110891dfe1db83971d8105063c281410efd1e8609c87a0950f143485744a5894a36824d6d13d057e1eda4c1c3310f39234e15c82bf0fa51ace104820d0d65224615b87dc91171e942e987989113024c5fb479d8abe2cf23c4c55b002a3c3a09ec3ab0f7504ee09d813d0f390cce444833306621e22444c785066e1fc2435c1cf0cc20e8c76048538ff6174c3fc48478f86186c3ea48438f0a186c3c948158f861e0409c87988e931d243eb82af0fd91db6291852715411d261dc80fb160e2c0a3a2cf9d0f391c563c885d30f251bee13c82751ac91b5e3fd861d10411a4630c87f486270b1c18946658122086c129464b8c524112311c46d21ee222a236c46d08d6118444846118c2211c423388428c23211c23488d284230a9c10882a08bf31bdc65845b1939e26fc47d886b116d164e3b681ee8b23055c67c45898bca18422c3cd870ca235fa2b7c52b0621159e1de8f7c8a770ef407481f488570e54288842b1cea32ec18384428a2f3a2473844f586820e1459544e78d1a1d4c4eb8eaf0cd511667448ec8889701b43a244498052106c0299136884f09e40564307813a00fc18343f783f60d740f243d98a1e14ac1d18e75085644447be81f9013a0c1a18cc04f06310f2603783fa86ef40347ae826e800b275c002828c86e714a481843118a1a11dc29d430787b23a3a0c8c3d903210bbe1ec86d684570f643a4422187b21bea108c3d922b507f61ec8f04834b0f6431140b187b202c20b1c3d91ee905861ec8690820b0f642b3401f87b2007a03ac10500e9037606e8c91080a323a06ec41f0826362a042d0930971017e1b68baf00be0d942c440838afa179a02fc05f010a2e6a038c0531b8d017e041808500be01c459089ad00d205840b181bb111203720b1c03317122e145d08b610ae2) (ReplayFast.packedGroup 6 0x1a74366873300fe3cdc15e85be881b15c42d1840d0d9a1c1c39985bf0c0636d46e0843d1b2a00d400b80df042e09b4242861d1f6636f2206c5f71fc6403468443d98b463c94684840d1b5e15c425583d90e663f8c676440d9e4a34242068ced1fc61b34383845b1b2a111c6da82510aea194c13b8d870062084c69d82df08b334446de440d8dbe36e42d183d91b5e16943678d331b290f6630386a6805b168c08b811519da342413a802d0d590de680383d900ca025412881b706f2361a1eccd9f04a2353c6c3872d0db20e9677a845a86f340f469d437180d2083c11390071b5e02542b88ec304aa06ec02e8d4e86c719746c3419d8746307a005c00b000e067219dc6c51d121d4c393866d0c0a14c2119c3830dfa1bfc744868d1ce2069c0ed40038466000a199c4130ded0c3e43583d88517142c1b8425f873a1962106c40d06f1082e28c8c6c825f23d409741678cc2059a0ebc02d2119066623e8498832f116439340438742179485540158fae082c1068015072621142e780030086006c02640438726082c1038283019a0e4c42285cf0416081c14180a710761d543d34015802a1f5c1058207008621141438e7f07420e7c05387fd032e066440541978ffa029c0cb82b3075203143d387770a120cf435d41978f4e065c3f54043802a1f5c2e7880d03ae006c02141d78b9e000c105820d009a010e02181d70fce18cc3b241d785660ad43b9404d8cc22d5a021c207041605b402187a706fa0e643fe804d07520ad441b850906c62e5c1d28790809b081c105816d02761e9c3f587e30f160d8c3ad87db0d321f0438a4015802a013440641998f3e065e2848b45051901363eb820917622fba00ac7d704be00541df833b009a00541058207061e14240cb85cf0f161d6c34c828d014e0a0c1cc87fd09161a443c841978416075c1df813b001a007410382871cfe029c0ae87fd051a1b043ae8e9d0c2a1a247ce404d8416081c0cb87a6802b082c103816d0f4e081c105816d07060054026913d0dfa1bfc744868d0abe2b1c3c983011ce2069c739404d958e0e0c10387450f72157c37f813d078100561978207041605b43a283bf0aa608240068015003a08345fb805f05160ccc0ae831b00ee1acc7c583a1032604440268f8f0332127423d8287096604a2145c32f041a0e6403b828a84bf1f5c0a0825e874b1f04400425f877e0834103825f06761e9c1c1830f0abe1bfc40a832f0f3a0e9415f89ad05c620021d2c34d0ed10d8e1c18982861f1ddc15f883684bf082c1038197873e0334141416d873e2faa021c20b040e0314141402f805a185a00dc25f0dae006c3a28ac7005d006e36b825f06ba010c187801b0772065c1d2821d158e1e9c1c18687078211dc37e8e8902821e647d2816d05761f5a00dc5610ab617bc1048015003603e43f6835797ae18fa187c25f1019065e197881482e70444141407d80ba3edc6dc86a31b55010e1048d7b0dae15842ad807d0e8a17c40218dba80fb097c03e8201005d01f612f8815065e08246bd807d06ba1cfc2ad8015003a15941dc864106ae065c6e087251aa20c3c3cc87fe80fb03bc03e86d68283156c2a98209040e024c0a0407d834615842ad8209002a081c6bd8d6d0126095c64f8053004e01f44e8869d1b7605cc7898da084bf19841b1825f078620521b1cad7001d097e1cb83cd214e15842ad85f107660d8c1048d7b1b760a5400a801d0f5a1f6c84c819704be1e0a39fc21d0daf1dec077c6d701de203236bc2bf107103be0778661001e0ed456b40ef86c61eec1b187ed0ac2156c2f880fb01de0824069863f99f60a546834633857e22422d8c6ef001d141e1d487ec89770d0419e878486772b1c19d436383a219843bf416d8f6e1e440b68828860304ec418427b8ec218fc1c887c683271ff400e800d02ca1e9c36b85530aca18cc554882282771e9c0c9883b027609ec1b1428b86820ce43c3427b877e18fc1ae87aa827720ec145827b0f4e154c006801d0aca04ec41d81930ec21e9a0c9c83b051609ec3d38553001a00742b2813b0f4e09ec145883b0e7e141c294830108f612ec1d3813d0326200a180c32f05161e9c2a9800d003a15940af862b0f7e0c042d8473f865e0e0c1e0879b0dfe185434689d7026633e43c646eb8c2a1d1a283c83b051609ec3d38553001a00742b28507027718b40ae8cf90275141e2ad8565068a19021b1c28b04f61e9c2a9800d003a1594316815d19f204ec41d428b84f61e9c2ad856505160d8c1a385070c821e241b9450784f60a2c3d38363068e1bac19783830aa615943158507104214242ca83c10d76173c37f80a70d1a1d4c0ed81330f7e1f4415c87950ee1141e2a985650c5609ec14587a706c60d1c375832f0a520e0c28383c10dfe1a340ed81330f7e1cfc3ea850d0572430c3bb473f8f4e09ec1458363065e0d1c16186eb874a447c3c04363865e154c2b2862d06c61b5c1c186eb10421e6c1d283ab223e1ed2375c3830e7e1fec5a186eb0d1a0d64837473f87061e6c5ce83a50756447c3d743638a5233e40dc878921690a2e2a98565051618b413d87a70f8a20ec3e983630e7e04cc67c8767173a1ff23b3c33d0fe90d8e3d3827b051620ec2a985650c5a14a410386d70a1611ec1b88cf90266275c360875d0f16173c3b38847050e21141b183650889))))) (q (q (q (ReplayFast.packedGroup 6 0xc46bc8455051e01446da871f0c1636e2028c0251b2a00a42b983e4806300946ca8249193a107c0298d3b004a36541218d6b0af6092464e82471b0e08240188d9f00aa075c6768051074a1a7a028c0251b2a00a418c805100e100c60128d950492327401482471b0e090c6b5807d0d3e3bd478b80df0ca6005c82f84851b6a09b40188dbc80fb00946ca8249193a00a418c830880a700946ca8249193a00a41238d87048635ac0d780fd0da60ffc1378d0907b2102417b40319f663702012c025193a014c6d78031049235e2018c0531b5e009403e8c9c804b00940298daf006235ac1268d871a22196c6de403180a636bc04d8d9f200a00c204dc02d1af200940298daf048e361c22c8579004e158c16f907680eb00b46b540719a9e0c1c6844053804a344432b8dbc806300b46bc402f88ae29fa012c071004a00c404d8d6a804b00bc68480711b5e34ec64e802500ea04246cf84291af232746d7830300a616bc6dc4109993a01d46bc80711b5e34ec01284150212369c36f816f1b7215b42b58dbd1b6a09f46e0410980e236bc69d8025087a36d409a8109021d014e2cc8053052a3b0c26a856b0819043e21f8cec80eb01c46d780311ad608fc1b14031805e34240388daf1a7600c403a81371b6a043c39a8f1720e6111c676410f993a00b46bc8daf0286367c20a85b500aa043c6d3908b0bfe33b46dc809d0226112a0a1c02d168e35e209bcc9d005a35e46d780310c06194c78b8735021e2d1c6cf410f882a113a03ac02d1af236bc2248f170e6a043c6da8603168e01d46cf410f805a35e42b8843d1b4e12ac3658d9e80eb165c2088694805f01d46b580711b5e34ec018802e8203194c13b8136805f00b46bc802f19da04047d88d9e805f15c407f809704ea00ba080c4471b6a194c3668f3b021d01d669d8075004a0402087c20d087e369a03ac07502033274038809b9b5e0206125836280eb01c46d78d3b036209bc34e8f3b06ee35e40818fb11b3e04d41068db5087a369a038cd3b00e2342403a8d9f200e327401290051af200b46b58f1300e6353c2cd807880eb01c46848d3b00ea369c21f8ced005602046bc843f19da025c07f843d1b6a109c35786d3048608546b54081887e33b42d1843d1b6a09e4356407580ea01fe1248d7900fb00b41278d6a80eb34ec0388d09020e115c64e8025081e0b746bc82471b0e0bdc03a869f0a823c5c12382431b0e412c6b54075881e01d203cc24d1b0d01c62c08d3b00f235ac1218d79049e093464e8d87004a06d403e8da7021e2744038407d836a10fc676810913a2020203ccd3b005a35e403c8da7087e416c6768d9f04ea00c41248c9d021201541238d87036a1c8203ccd3b005a35e403e80790492327203cc079021e10940d88841048e072203ec0fb08be092464e8121088e40146da8d9f0aea09dc0b8402d805a367c03f8c9d200e36bc03e8da70c0e040468490811b720a5404d80fb0222050c676409b8136365403f8c9d005a367c0808d09210236e403e8da7200e36bc01e842306e1040603f8c9d005a367c04d8d95200e36bc03e8da70c0e0a4c8068a1b020e1b6c67686e7088e0b0413b8db480fb01fc64e802d1b3e026c6ca90071b5e15c4815843d1b7236d42ff827700fa342480686d90e763faa03ec07f193a00b46cf902b1b72026c6ca843d1b6a17148038daf0bfe00f4034820f044e04541818255012a34342ab854b037a06ec25f8d4f08f601f480485d50db1026e04d822d1b4d026e04d8d09005a367c08090811b71040604d8d0900fe32742ce860102021b3c6768037022240d41bc8dae820300b46cf807f193a01a420c8100845b026c684803500fe32740168d9f20b640ac6d78db9045a1cac78b8735083a4052116c27704ea08b204dc07f193a00d40168d9f00d2026c6d3845302033c4c6d7409b80fe32740808ced00b200b46cf902b1b723edc36c8f170ca6026a080c05900fe32740168d9f06161b342fb8fb7205636e203fc22f1b2a107c03f8daf045e36542bd802700a600b46cf81d719da0c24081810080ff08bc6ca857b00a600b46cf859908420aac03f8ec31b6a0a3c5628db8845f014c0168d9f045e36bc22d8fb7201a36e48408d0888b7009c36c8f17089341cc329840d99da111c6da43d9a0b6367a184d05b1a1108be0168fff1b3d04062bd822f0ca60c246da407f80a6166421081010bee01fa184c4410892369a117c6d307fe107c18c4081a2a636e2016c02d010210146ca422d99da026e2208db4810300b4040840b1b4d0206040858100c210f421f8db519da085436685f71f6e01c61758db8805b168c030820f00e232741ec8da7005a026c6ca843d087e36d41438ced0f46085442c86cd0bee08b415b89ae80e302042d18061004e01c46d3822f19da075c08484d50aea0c241478db50e3e36e2038c0270102168c03086df021e36e403885a50d3e1a7478b85f70ca608b45a68db4845f10fc6ca809b81361c1c22d409b8b4601842fb8fb7045a21dc6dc408180c236bc2b8822f01363274013816f03ae02046d3409b9b5e08bc2d183d91b4e026c35386031b6a10f43678d94845f10446d7409b9b5e33b40408407087e3652040cced0ae2168c0308ba71752103464e802700fe17dc3a681011a120a3c089809d01e601ac6a7822f0136020203fc0270ae2) (q (ReplayFast.packedGroup 6 0x28a452282e1166d0f5e15c82bd14d90f4e4d182bf138507761c381dc840f14342998206829b0e7c0a643a581923bba0c9c501076a3b1421387290d1a1d4c1ea85f307c904e64c08b3313a500c601884d713d100c628083a5032604e401843a5926240dc0d2c50112d628ac36184e8827311a41e989b3027213a20c9c52307a500c629891190e4e00c449f41399eae4492097c5230d3613a2005cab5113a002c15f8ab2813f198c790407b95361a2c4b44005834a001200cc1a50a91002e46e844b14de0f5c49880191566002c44e809f07262cb4362896b089e2dcc1d2400b8016205c1fb400b80be32ec1e5844301da07441da889d0bda002c09c89c480172274546800b012a017c295850d00f611bc0978c9282730ed41c982631fca1afa097c00b025e025421880dc813f17b44e24019913a24c41eb801901ea0fcc2fa8449128a0adc4b44019913a074429583b7088632ec3508009013e00642fa83f31742064c1fb86351a6e04e415b89d288a70e4484f444f948e2bec54e444b913a2acc37782bd1389112668380d301aa27c221dc07d161910ae1f98dba88431084537442796922a72210c2b314050ffe1ff893088332c6c012440d965a1ca401d43ff953a446c4e243f796e628a21f2c70513190f661db8e82866f148454e410d866e1aaa07fcb1d01fe04345e743d787822ac21eac70512150f4e4a282af127d0f0626d88dc874b0b74515439d8e0a28a21bcc3b3069241ea1bbc6c71e4d0bee1cc821905920bea1b8c2190abd0d8e88281451dce444410a80b701010d0e2338e1880571a3401543199d120c2a189c3b108ce036c707430b8dfa1d441e083098cb61e82183c615201100ae0d2838f0a12275c0ee81250056414a180c5090d721d445a8878a85ef098c2c441a5834a135c40d42ef8126071216ec343161d0aae2e48ef684fb04e419f8eb2845b0edc296822d15a509ee1bf8cc884df061477380c9816e032400a422f8afe15f40ce413b9612030c28d81e1028a04ea116c00303f108ae0bc818301bd04ee0f2835d044207d41fb817d02760202110c0e501c2005210ac3bd00fa07d20fec0e5223904ee276813a834b20d440d81a50441075e23b8f78835f19f410041a583ae203c0d2852907a6365c29c843b0a790696286881b0cfa20f42948537103e117c23b84d309ba20943cb81fd05da1ef43d481a5035e085438d42298a1e19f429c41d7903608a40eb84d31049075e294881b1f4a11dc3be81d709ba07f43cb422990360886263882e81ef143407b8536842b1d4c34689d70dd63a72106c5291f5d0826038801507da12620ebc81f103611940eb420780be13f20ebc7bd103e0eac0eb41fda24206047d7847b03b327ac25c41d781aa0f541eb85270d2e07c20ddc385227906be1ea83d708ba03543be41a58a4e207a0c9c3911ec506460c880d701a6258a0c8c9f501aa25220b8c615188105be26d88c282cf122c42d831282c30e3c56441438bb2006a0a0c3850c4e1fa209ec50f0cf504ee06f8f2b014904de0a280de826b199c16b861b0c5e3612091c17f224606fc07080e500e1043e3448da8821318243ac410585260164114400380060c1a07ec003085503be001874081bf000c60140bf800602fa058c0030321026e00182ee8103000c115407d8006088203cc00302cd01d6001855c80e3000c0fe405d8006069200fc0030161007600181608037000c08240158006007a007c05d1f99000e00185b10ac2154c377800f0bce1a041038db71ada09dc00a400f803621aa006c5111f45000e0018075001d000e3d3880d00f201f404080df0cc2081c00a8003001a0e7400d8ec0801b12ec006801d02ba01c43fc801500e2081c0778275013634c2077c38307821bfc34686bb03b2140c09c878e81bf203403c807d01021a0c1038d6d002a09d413b875506021e4c2818b6e813704e43c84081901a04ec563801b0f5501f6040807d0276050436b407d80fa1e7c103880b071e026c053828d0d821d7475a8e9d21461ff430a880706a61f7a04dc80b040e026c1a9827b11121e8c358876a8137202c2a98565040e1fc4316861b1ad233ac13a80148103203404080790ab6154c104820716e21e9c419838306a60cbc2a9856507821bfc34687531ce61314099809b0c5a064c3b1847b2011026e077877b07060f0438086f90a061aec05380930242046c22f85310a421eca040c55b0aa608242b2820716e20d3440680810c8a009404d80711001020688f801b01021e9a04dc639105902061038683107635b400a827504ee1d5203fc639004901f6563800f01de05043b5407980ea01e403e83a7100501f6007880c80f3003c3a4880d027a141c3a2877a80eb09b400a40718576005202ac39b043900ee2808b4880633a24274402d84b600ec12a4025806236bc0128d95083a00b2029c73103f100b60188daf004a36540168c9d0052319439a869f004a36540168c9d005200c46d79015063236e468490810246367a016c0311b5e00b46bc824506c5014616790fa805b00c46d7802d010235aa018c03100fe3272018c0311af201d403c80311af200946ca802900a6014436e83ff0aed014e012841f1b2901460188d79004a365401480510e1e1a942bb405180a2367c02990611a9d014e0288d9f006235e40128d950052416c2cd8d0880a3) (ReplayFast.packedGroup 6 0x18261548201077e1a1a290c47b0299052616781492181147622680490df50aa61548ab68833024c74f43a790be281a154c9cb074e0aa41ce8418874f238c26e8a8e86ef3c9c1bb86c50c9a0e9a20cc41914e90e9e376827c821b0e9c0864419956e0aec4e5426b84d63b8a1f2c6430832292a1cfc2ad140d0aa61588a0680d30e8c28e90e300d1077e15482650acd05360ec912081c303840498567037d048e049834d0245051e1a9814681830e7c0a680c103be425c0a28232828f0f940a385208bf314ec074817702fa007c84b459984622d3c2cc834d0bf117f604380148bf3039c071866500290f9613183e48acf051c0a9801484b30cac6b1825887cb0f942b34545869a2d6a102cb53145d080e10182050de9095e3e7825689cf0e3c27343f984321dbc2668545180d049609283f88be719f485345f1804a19343288dac8bc30e842f0857f0cf5178e70d841f19951776787830317b504961e4812487af0f5c45e45af8e3217e2092c5af1f620a92002c125000906460c8886c8bb714fc42b451792920aec49d436f84d2145a17ec36f06c20bf22b9c5f50ae5147e03f8a38866f147c19b45d988e244622eac23104b11726118831b054a09ac2e490328a2f0ee47b1423381c6039c00a41b3870606cc119913d0d7206b428b41b39ce60e0c11981b32279172631e85ee8b7f17ac4b245b58bea19fc6dd45b189b6133c45945658b1214c214bc565052e0a5468945a39b4a0a546b9459b89b6135c45c45659bce0a4c69245618ac21592119c503046511b6236862284fb0e1c13e45218732434a1a1c521068509be0bd826e87a701341e9459984c60c6a2cbc3830f35164e1d5859281df0e6407743a987520eac4a545898a42259a2b9c6871b7629942f58a788acf007c3b7453f985230b44f34069844a0114020853e809b03ac03490b701d601a44bb80eb009a01a22b2c86f10a2036c44a42d58b5212da034c2d501d60e4c2b280eb00d20d5460d4565878e0edc07a42d580d214bc31184790bea21bc6d282971a0101a60758069216e0b52174c51307d6126216ac2d501ea01a429784790ac90b56034856680fb15cc25e406b86aa096a034c0eb00d225dc0758069009b14bc3a58e7d01961afc03e874b1cfa098c1da8b1707260a1433f8edb1db23adc1748ecf0c6208fc23d88811e9a3ddc16a806f00d6013427884c085ab0ed4131839305aa3b6c5f78b1716c50b96172807c8af711ec580457989c23ef22bbc54f1dad01a6075839300d20f1c1db80f50a5e11e423685611a0115ce23f864088d300f401c8498884f140428184688787136c45742899f620a220c6cfb121260caa028c18d00a10a265ba810384b62d2c1294095820633f2034c52f08f203ac1e1835500d22bd407a852d11ea1c8c04a8be480d3109c23d86ef01d60f0c1a483551e5a2fec0658251012a004c03280691ee612f4327900908da3e141448da48ae3140c27f892c8adb14bc23c442781d60d54213456b897a11fc767442789b6109a2b0c56b01a615822b5c96701ae252a2b3cb7701d5159668585651b51067e0cf8c7d036632322b2c4710321158e0e986d4899b0864385876e884f14bc21382b711b1109e45d84cd1171027e04f84268ac303544fc455d8eae19ba28cc429083a32ca075cc7101d614622adc4db1191154e2678a66832f065c73d45498a2a192a2a0c4e30bf9146629786231765141e26b888c89db11ec25b80731f5d13a62d484bc89ab0afc1598a0a88d3135c49042ab88d2288a03cc2ab00f112fe26b888489772134230884e896721c4230887281ff140c07f44ab8a02140c48d448b94d628545a1891c850f419c14340eb8a5e11e423680ea83b3060429681d91f41043e23c810e88db11a4236847114fd11760e98af08843108405c801488b70eac5aa41418672050222cc52314a906560ca818d0029113e7cd8a130c322842224c4e3208d109e2f185dd0035108600a81630d690f961a982190116443a063c18507c902d605a80c6881b133c52f41fb899e136c46d418b86fe19e4298407d8a5a0ef40fd81f9031601f21fbc185217d0f960bd801487af17ac46a43d5a1263eba1e9c03b0402002a01dc00b05c219f455882e10076002c1e0839d872e43e21b8cc0721760bfa187c2190ede0a1c338870a85a30b445d242e3a20614f2170cab314de0afc44e41a5877a0c3a063c0c70029064e26b895c81d71a1c6d4407b8bc2176c00d400b956a227400589c5057a2aca018c3b921d1002e0058031072643e401dc89d14060adc559403185c200c4005889d007629bc15f896907561bbc497807b0a121b143e1875304320e7201dc5670a560ef40fc80eb0102086c1718e9914de0e1415f8a45125e0ce43ce403195622274005803b034a00c40c98139872a43e2018c03113820abc500403187a600c41db8e8306e204e448043d3872a2df40184371856e0abc4e141a595621bbc01d800b113a06948778393153a10341e941a58dde00ec005889d16d625ac501893109d206941b886c4807700ec44e8a6f057e2abc4b485011bc62a6a1e9c501124a0f547798b4885c70ef4131839f029a014c10a807d010228ec0fd405382ee051402942e18842227201dc00b113a10841eb83d30dde29bc15f8aaf125e0b8401d8a9a85c30e14394872f165a1c0c1af839905c6))) (q (q (ReplayFast.packedGroup 6 0x148c16b807b011e327c0278da9023e125421280d1009630140a581691a7a07b40d88e89114e22c418088ce809f1214047845f009e0344073821f009605a4602404f993e03ec6858119009e10fc6cb841f0e11023e13480e3085e02cc052404b817e00541f6815b011e012a0b7c30702de0b5c03d852f102e06fa0b7c16f09a2221c15c85b0861316bc38c83330de50c1e297847908da36a2111c4a30c863e0401241bf959a1a0a0d1c52f0d0e05be16b881700f5043e08782d700f60ef4741414f8ada11b42a8407d80fa12e2087c10f09120b5c1ed807a828309a435a410f89b614bc308810f0a5e2b340fd407b898a01ea097c52f1599037e52d846b14ed01ee0b7807b0a5e037c2448351079e19fc1e98ec506d2010a06fc09b00ae05bc03d896b037e068c06f89c311ee140c0a740df81be135c54540df8762148c0a08503025e227406f853108d62a320a0c1a3028106fe03d83c083474384225414f832e26ca0a0c92f056223da05dc11f023a021c05f407b82de136403d80570446068c2a480bb099e2ab205dc54906a202ec2b881970611037e394868d0e4e3a241c5814103b502ee600814f21e202bc05d80df018e021c0df42238136015c03d852f044619fc07a846d08f2349c06d80d3097d088e03d84d900ae40dc2a48571099e2ab40978197111d05c623d9009150205c44d4407b80ae026c111807a811b02342fe42238a5e088c33385b512ce17ac4b942238a5e088c4b885bf0b69088e2a4823e82c3000c0e3407b82de015c04d839b21c201ec1b88161128225c447780c508e1058603d8371060e16244ba822302c2250c2e780c50f9911c61a783f8860f438418388e911e203144758e7b0e520d3c3e687530cd2133203dc37100f6250a1cdc04d12860dc615889728627135c52e4309899e2a62183c5010a0623c20d9c11d215a0482097c471025d05be0b78ab300ae185c02a830702de0ad453689190a06065c530416f80ae0c1c30b805502de06cc15a8309154a0e0c28183b11d92036c7448bcf08c20c2c5484309876224d41c2830b1d123b2449341b38366135c52c41b380ae06cc281819709ae294a0d9c91b062624520b7c3070c2e01540b782f1061206cc26784d7155a1524466430989b6133c454854912550bc615a805682df05bc26d84cf118e1524533416f80ae0c1c30b805505e2140c0cb816f0a921032178c4db099e0bc445243078136015c4ac82b512e5088e233846b12b507de0fb82b5055a25020fbc955056224f20f3c51309cd015e02b89d8828304cc2db40578b36015c0a0837106a2024c74d41a38a5e338a0a0c05703ee166c28c80570282135c4bd41418282199c0d184c509ae002c23d886502ae0c1c39c41a385da23f20a0c141099e25fa0a0c4cf10d240dc30488fe80af026c2cd85191296148c28081a303ce05043f289e312060eac1c2830b099e3a2473881f1000a1a3436086ff0eba0c240dd400580ae00140ed41418136166c28c86231296148c28084c509ae133c1cd839913be0eac19d81ef03e205a406889ff02ae30140a083471f8207141118087084105064f4847b02ae40244ed861502810e6e4ef82bb12f5079e311839b029e079a311c4c50c2f0f4c2ed45198b36146450645b786a207bc0b482ee8a3314642a4837087b30d1c0c3863d065616dc25e407b80f608020fbc04d1c52178a04dc1f7013627641ec89e68c13446c4f745578aae2cba0fbc6090c2e17d41db81f70a5e188c5bb8393078e288c51885eb143a1d2c2de8d53049a36aa311c995056228c230bc1f701362852304c1f710f20adc51844b395ea373a155c2ab0965156e2628a5683ef07dc04d8acf0ab515ce31c887a8ab714bc2b942f18a92245a116c51b14fa08b40f241f781360f642ad40e18c72294204dc0e101362762070c09b056a28c204dc2f10136166c07081f70bc7190c01289dd0c72280a28cc4c514050ca619489ee86e3133c4ff432993f627f41a1897e8137026c178430f811e048204dc3bf0a5e0c3c04d80e10d0e0ca449b891303ee24c432186390bea24a42f58e6a86530c3c070850303ee190c01281fd1566291c5ff87010df239ec54e41fd8c720ad4527417f938a18e44cd40e1a2460d1c0bf81fd01c10c5615688b6861f136c15a88e481373a8c87880bb015e026a0fbc1f702a607dc0c0808d03810bc6165886f0596309c166c4c507a50b2e15982a9856a2282132c4c505c108fe26b84cf151108de01b8f9084130efc42b415f8a26082206cc179065100ae06c8057005504c61af813082bb057428c85e282bb105c21184251969039669781ab18f902f666584111979004e15483a10bca3adc05e8d5300860da400982f1078d004e15480bd0086099413383a1018a179475e85f51aa63adc30480132076092c08c80e5150a00741a48b87049a08fc05883fb16c9004e154804304ca17946a983a1018a3af456c85f5216618240d1815f0496046407c80210026001c0ae8d37034e35320afc2a9017a010c1b483a1078d02f662e82a880f742cc1d08219069e0c3c1b880bd02be0b2c03d415f869e313c1b48e8280f7057c5688629061e0c5400f82cd011201ec11b90ce85e7071c17981c08c130aa406285e50c12238c53a822186aa40ea0fbd1211802088204dc08109c613840fc81f706ce0394110809b0261) (ReplayFast.packedGroup 6 0x1d6c74486f91d9214c44bc845f009901c6024910706d602a4038810f026229da038c049161205140f080c300e102a6024821d06c22c240a281e1220e030c1b5851b00f202cc1d580bb02e202a4068823308b2117c0908087219603e205dc21d06c20df4584814503c2441c061836b0756148c05d85010152034411981f10d8a1d4c33582ad0652187c02b40bb80e20aec1568a08816701e40248b09028a078406180bb00e3023c119807081531ad4038c015010e0462024c0a9009204ec0388a79009201e488b8a7b022e38644d34071809229e402481170166012403c91170152140c09180d1005e14bc22c8531043e0ebc1d8872902d228e44f3868d01c6039c24580710292005434383ed0af6140c068845914ba0ec44f380e714ca29bc1fd8aec816701e4024895881532474024c049016602a4291812301a20eac0f88e890dfa03fc075802f16aa2152024c0a900f203ac05985030a46048c06883ab03e23a2437e8c3b0d8a1a347398c1507062f3c0e5802f16a209c413a80a708be03c415582d90d2601245de8b82815304a403c80eb016602a403c82b9097502a628180a90e521592054c5030d1a02a442840eb8166048c097852301a20eac0f885031d121bf45e780eb16aa00bc4c58461131103ae1d5852301a207c474486fd01d501262268049178503ae1d582bb16aa03aa0adc179029102ce09180b301a2148c1d581f11d121bf40178b55121d04ee4418a652236269a08dc383023504c615889e482470c4c0988123057604ea040c1d5010104ee15a89848247048c098c4d7152503ae2818523005e03ac2988a1908c22882091c12f0246068a044c503005e264c4c5898d1cf611ec0444123851e0aec281802f132a26e473d87270e5e3a243818e7104f605a4091412f80f225cc15d812980f2250a052c3310149048e4cd8545130903ae1c185030e4e1ca43978e890d1a1c0c73881db227a05a4099832f05dd02ee0fb8516816701e4479408382ca074c7ca40818a2613f4217815e803b11ec296818109723ebc2d981d10cc22be4216801d1ab607640948ae306ba2baa03cc08101060bb403c84c501060f841ff407980f2141a041c07901d501fe13b8dfe80f3020409d80510136048c03c8521098a280c1c4865f1262291c4e290fd0396020a03cc08100f201fc2908ab480ff01e4251864300fe294203cc0bb010214bc098812f01661a1c03c8a6e825f04c402885f50a5e02cc25186430d0e29e4532812f147104c604080510bea14bc1df8687026210ac03cc6610a26074403c41318946190c0fe8024825f17ac31c8e6a8177020402885210bc501e6296911f030211ec25c8fa115f20d742d98078810302ec0ad808113fe0abc4df40bb82b604bc44d40818176014e0f0805302ee10ec0404053877a08540fc814500a613ac098415b82b62a9c1f088c482b704bc0ad83bf1852215a0adc0bb025e0efc017852f06c618bc341815b02de187c6df416f939e0ae4451415b805e21e40a7c2b9132904be09d80bb82b6133c05d89bf22362a6205dc4cf113604bc26780bb13fd04be267802f0e6e024c0748337125a140c513811f0232117c05385310e3a077208ec639122502ee4df82b1155902ce1cb8b7c81070eb4163808280a3024c028407b8cfe4262026c08f0176039c05f90d9002900be16b807b016600bc08e804d063a23cc017814f037e02cc026812f098a064a097c11d08f604bc0b78503016601344a88bff0dfe079c4ba416f816605ba0d1c4d7124505f6049912c800b1a34002412f805e0474877812e81bf11ac48f40059d12197c0e681f104060012059c02f023a053c18e90ef02ae14bc1a980930166037c0df855b07562fc40be81a3038a05a418c8e708347068c37e8e8903f5068e15d81a282fb0eac0be81fb9ce205a40e241bf86a60b241188b4f157e2db400a80e304d20c6a06fd0ef159902ce017814f01260d4c08e831d02ae152405981c502d2037c1d58bf11ce23a2437e817d05760c2c0d1c93517fe29320bece890dfa2fc418588f917fe266206fc02f21de047418e8549034611ec2918157095614c40df80df071a402430a866b0ea23a240be41bf89ae26720d1c5230e4e1ca474487531ce207bc1d78a35146e244438b899682fb07bc1d78a38829f05f4297814e82fb047401785490e4a131401d41718a0213fc4de411d823a133c4df416f809a00bc877895882b7133c496411d823a133c15d8aac823b133c01790ef14d5045e2338a6481670ee4059410f8aa60d0c20640b384621b82052c1750b250226273872880ab0b2455f856703aa0dba026c02f009a024c026802f00a314ec0be817701d202fc08c404d809a0ef4017911f04c901361de8ec5005f00bc16b807b00a200bc02682d700f614bc02a864701123aac5d6802f0a5e1a245fc88d6811300bc1e984db0445015601783d309b60b5c03d82dd0445014613180c50edd013e1d788c08097088c46e402f834612240b7805505ae01ec047810f08a607ec1e185130e4a11ec2918427009e02240258c05029601440b48499014a36a401780d103da1b1474487530dfa135c0b88467147a29645488805119900be6d48bad175e342c08e8447088a36dc25886051b42102c01740a588be045c21e86c919de36dc13c899a809f05bc02a81a303f61c94213810f0786)) (q (ReplayFast.packedGroup 6 0x2f1c58f8ab88237065c84d813902f2046a0cbc197057603220cbc0c912e628c42928b05149e0cf41c0859302d21062064c007019206740cb8ab8833b001c0d1819d032e069415a89cb0bf2281a0d2c007067a06940dcc0071265068e55981a301922aea0d1c007033a03240d18ab6834b3ad43ae8703187625ba0d1c9371d6a130c3a881cb0cbe068c74c909b0f621bc419e837f13fe290c62586390521068e19e89371d6a1d743818c3b12e505e62958178833b001c5178197819211dc7cc417988ee1922002c3ab0a120e0c61d8593000a1bf2064c159019105de23b90c682b3001c2a1801282732acc2638a9282370ad426189fe8193271426389b08177014c22580bb019214a428886810a7103ae08d8138819302ec88280eb037a4374773851100a6112c7d186ef028a11040648e77033a289403391270bde053e15285da827310dc70286551cc1046e30a864d086e196c70340eb80a6112c0e780bb0a5214443308fa31dce10d427e847f21ba0e8c075822f0c62110409e40eb81760e8c075813d1dce1444029844b08823e8a075c0bb21ba449c029844b0a52441407581b90dde01a41a683e700f903ae02980eb0895036628d80c9002a03640f240bb8dde02ea075c26f038d02ee0038b13026102a60038a8e80e32fec0984053800e014c88489ab09860562029c05300e20bb40cb407180a601c405486ef029d02a6029887880e32854029c053027203aa029c0eb00e2014c08d80a9017618e44a88a4f02f20aec5218f091335046e054809b0177128c05480b58c860092038c0b50152071405d868100e2219c4ba407186fe149403840bb81d6069405d8851057e25ca05dcb05149e0afc43d40b58152026c2518643038a220c05d81a3146e02d44ab40bba1ba05da05ac335058e02ec0f940a9838a03ac05a80a90cce1a043178afe816b0ee474c851121ba05440f18ff30d020d8429c84eb09323e7c2c5862d1db62c5a054c0b5038a3a6437780a912e902d605a833d06fe046c450913d0dfa3a243e58aa4823702d4377811a816b02d453d80a99dce01a407584a3169e0d34064808b157e08e416880a8816b0714075867709460ee45da8fa70169071600384a3038a0f920edc00715710766003896e838b2e340874171800e272a087c007107e04c2075c0eb021e44244ec810f01d605c41769109032f130c5134171821e03ac0b882b3221228520b7c007145d057e00389aa82b3001c0ac8896821f001c0878a068277001c525410f82be04ea075c0eb02de03f40cb810f13ce0afc5054197821e0acc0cb816e83471a0462c862f089e39b20cbc0eb1d32128c32180fd0a3d064e15b8a788317001c41f416f821e128c00382c502de1a1a087c86f055203ac09880fd110503ae08783a901d60cf40b882b3058627fc7848c2882e3043c0b88f09041105e628287a4827704ec09440d3800e035406989f282df2e341f2410f82de05e4176818b0dde0bb4261810e8317130c55641798bb63c240bbc4c314d505be0b782ed02e3130c44d416f898621f478485da82c3001c503415f856604c6003889e81d704c407582cb026304c4377815f1146273c1578a0c82bf04ec33e82e282932a9444a846f150504ee00382ed09862aaa098c6ef0a7e220a097c007154104a60038a74824701bc03986b6823b031473e411b857e045e15d8860821f0af44df40ff916e03be15e88e481d7282c15f886e800f001c26c4009856222da003c009059a001a06cc3610d6902d61a680d9016a060c88a409f84c60e4c73e8375013d037e2d5832a814b0474498409b8c7228e2044c3fb079601bc0fa4081872e2e7a021c8c905762392002c0050dfd0026003852f0102098c0218007010217e426b800914ba257c1d580930b32046c19c8a3e8103135c0048503000e02041c989ed15262df44af81971505020626b8a5d13da0ad454940438726010c07f402f868e03ba004c02f01d60022017c007001203142f282208013001c377891d126e0024040802f01be0292017c501005e24e2040c081056a2412040c0070bf223ca004c937010200240038089121a0bc429183ab0a020cec0f880d104c6242473d872f0e0606ec18d8339120d0226040800905e2001c1cc85231252119c49c8385159203147684081800e0e8406285e51d7a0bc2004c007001223ca03cc08102bd01561a3805480af0ee48864049872a08b2020c05713a900be6348006801317e404d40078012001c4e64009800e26c4262802f0a460024281846b0a621ca43a980410cce1c1411f85130012001c0444041800e273c0248397009200bc0048503000e26e40cb90f9130900be00381288013001c024823f05da23ea003c00709ae00240208523111a176488d8a7e80130124003823f05da24dc17682bd1095001e024852f00f601241aa823f00f200bc1cb8f6d000e0022020c04101d6012207fc67f213d010603c80ff12e50026049825d04a616ac10585c0800f024c1cb820b044a002400380411e8903fe07f80790562252a07fc39d009103e60b081c881d714bc03d40bb81aa298a059c1871d3d02961d58523031501c651980a514a1012603889a700e229e415e804881530d342ea407180e2135c4d8407185720126283804900f200bc1b58b09220e0514054911714d201c449e8987133e26944d090a90ea2) (ReplayFast.packedGroup 6 0x4be0978cf104ee33ca097c27504f2374205ec0bd000903de84d80bb8046054205ac309000902be3a180ba8153137400240698a8e10e2002c0a9000a14a407b402b85761bf437f8e890a4e0eac015861280a30d1417d4005951a063c0028069124602d45498051111a31cc07189b1056227b2028c0a906b62a5454985ed18e626c2002ca93000a223415f8a5c800b001454a8a5d151a01a405a805104be130c544400594ba02a45468069124602d474c895f07562c7c0028a1d065e0bec0978a9280d302d4034837914b901a65468069152a02a4288813711a23a8c057834d143a0cf409a4137815213d44af852b01ed01a6546818f0152144454680530dde3a8c057834d01263b9c8828069143a2a241158137067a187411a82591b0900161c283ab1656149416188d10b262a240ba8a3f015e248c58f8004815f02bc0294133a0ce311a097c2bb136101c608f8070816b02d40d28a8c82574064260412583ee087c0fd410d8dde077463980d78262062c06b810d03c6048e26e80a8821b0f8413040d78372076409d80d7026204340b0815f02de0e1c110876d03e21b1474486ed0ea61bf475a8bff02a2076c0948397057a05c41318eb70bca1854142820f21cd043615b815081af04c406a812e81a7034c10a80d7037903f607281da8147028c1bd40e785ce09f2072c013026103863b6810c817f08240f740a5994e0f2463b403f807e01360bb86bf04c60e4c5ac824b02e5012e29490d0807f013423b8fa5007e426c07180a5023e0a6c14e8125017e066c0258211129e35146a486df1a8d02fe7d284dd0095029623b8fa501c6426c02683b5007e0d841e3828f01f60efc1228251024a193c0cd8643009600944a78d451a92352c6a385a100c2181c7a7404d807e0d8487c403f88ee205c05f803f0a1642c41da8ce7009a06c424d80a505d218b43ca82d31db60f1407e82a6817f03840478495017e0c3c00a40e19f4a038c84d819b007e0ed467390c108fa0d7c1e38299014a3e940cd8643009600940bf851d02220392052c585201100fe1da8ce701c604cc87084771f4a190c01f80e70b9e009405285d701c22ad2073c08f076a2b0401c8015029611dc7d280e32162190c673805f0ac60f143ca811105420a9c1248ed91db618b4075403f88ee047c0738121017e04ac0a5803f076a142c8588ce721a2048c2778bb90ac60f1412e84470b0a125a12ec57907d609747e8825285330a84122811e84d7153c7564231854209ac15240e385320ed41188349173e3fb41b0831b21d2038c76c82eb00590aa6287801285330d2414c421f82b62dcc10f429987723db41af8231064d090e2ce82988483409c29c41ab848235540d58cac848306b40da8c828287177c0a142098046062c104410982121e2a11ccd57035632ba05ec0bd084a108c2058cbe817b02f421484131c5d084664c81ab1a9906c6271903e834f143c2f040e581ca06c40d38c7e83e709a486f41d3a1923a54575412389ca350a074c4491f45025e294822881130eac58f402380460edc009809701d2022433f85b9079a09147f7408980460edc04b83db011203a400981d3023e046421f867f0dd102b6009867e812f004c33f85f504ca008c00981d316ee0f3c04b8e49015a397c0918e65049a375c13b8170824701bc7ea40ad880e181c3018e2d1caa10f4732409782463c3c789806f1cbe180c73240238046099411c405b83e60ad4105402380261a1414783bd01d20abc76c8edb055a098c15082111f6209b40e981e901f603146a9824104860aa46948e3f19ea335c02d809700460aac05642af97ea0ab60b882bb025107160e28170847317d411c41c585620aec0e242ab9e821aa2154c6031c8a180c20a8cdc8473004c3428dba83f339043018e3a83bb004c03d41d78bd6290204dc09b14dd074e06480a8834b18e451f418f899623420c4c1d70026077207ec11101f103ce284855c80df152c2aa406d83a613c427b81d5002a031c03784b88093012403640db847204c2036c0db01fa4384225805303121adc1db81f9031e09a40f184e10e860274079806d064a17d40b7833f0692360a0c7c39516d106260c4818f0749036e07e8260808306940fb80db008109ee13d81e28523057c098427b868204a2138c0130d1108fe20d823e84df129c6cd4007800e1c42102c007040909a60038ad884cb001c1d34013800e004a130c00707c908fe00384748473001c162422d800e170a111c007178d088600389c6843f001c456421d800e22d210ac007128d082e0038a048413001c43f4203800e283a0fec007149107ee00388ec83ef001c4a641f5800e254a0f9c00714e507be0038a7083cf001c4c741e5800e28b20f1c00711c5077e00388e083bb001c42e41d7800e27220e7c0071369072e0038a9e838b001c4f041bd800e25820d2c007143d056e003896c82a3001c55b40af9fe605440ad80af045602340e041a38aee3b7a0cecbd31d2d06560ab86290935038e07181951f4d065e2888ea3017505e610c83990ede077c7e0413f86ba40e208dc0510251026628483850cbe30ec35d85970b2a1bf437f85d10d1a275c09f82db0dea026405686a9056a0982015c02b03dd015e2d28056819314340eb405180a2032415d8ab280a3046c064817900a2001c1cf4179800e004c0b78933000e)))) (q (q (ReplayFast.packedGroup 6 0x1a62be85810a96117c2ee8d9104123672008c45f0b0616042be801100d211346e98d53014e033c0dc875504be174c0e740cf80d215f422f85810af24342034c25f0291004612f82590afe004403481310b3e224a034c01104be117c2c185810afa15fc2a5844d1ba6354c034859f0bba3b6408e824903de0a941ab89f68023097c12c8011026201a600981ca8023097c12c805f08be16042be857f0a9603cc2bc85411e3e113427d842f11263adc0b9822f019e00440348873006e3c3c447861d017d03ce22f85810afa04ac079868108be16042be857f0a96056409e835d06c23b642ee825f025a0aec15a897c825b0a8c124811d8c0a0472095c5790621047608e8209046e32da08ece1304963302088c21f049638ca05fc0bf1c6a334410f8e2082130cb415940a3814613f207fc09f1c4902fe05f8e17046e32e205fc24b017d03de0bf8ab281e7097c532401f8a1a007a076c1a31929000e08880028197007c0c3834704fa071a062c29d0a6a0a9c150401f803e0a4205cc4e109c602e200fc15f068a0314588801f04f61f8200fc151068a03145888c01037e024c065863d020608d40e2801f02f1032e0c3834509c2138c09540c582be19fa05ccf7b096d02c63898c3a813f09841088e38809f013c0a881390261013e17b8160809b11cc1fc404399a6087c71b403f8862124a004c8e50046212400482bf1191008e01188af01ee22f400488c9062a008c45781e30ade00240ac86808047002401188b700860564340803e8087002402188c8807f0024464803f0087212415f88e4807f239400488c903c6008c45b8e811156031410088e707560ad445e82630ede2c7c45f402380860026472803f117a008c004403f804622dc46a81e3009a239415e884908ee42c401f81dd11b63ecc473806f0c32097c0bb8fd51c9901360f183e311ce008c45b88d5009a212423b803f11ca236c2e9825f0c3205dc728819d1c95013607f8023809a008c058404d8046078c28680cb009a11dc06290250365013605c88e48047078c0d788e70b9e239401183d703c6235407788ab04be05dc08440238b9e008c02688ae8047098c1c982e5004501360f181af11ce03bc455878b0ea23a24026884904c60e3c1c988d50a4e03540f8875503da0d6402780a702d20b740fb809f04760a0c45f8bef041e16b4079832f0655008e4728023109206940f180cb076e14ac47a8cbb03a21afc096805f0379032e47280230173212415b88bc8163078c0d788e701de22ac1c98e7d167e2cb405380cb01721b1414686c10eba3a740fb811d115e07442218cbb016203b40de812d0d7d047608e8849009e1a2c46a41f783c606bc47382dd0c3622fa0d1c261191d067e0cf8d210456347a0cfc1f7047234720c9cec507220d9c61182f902ae067209fc13f0caa193468b413f9a5a196c68c41378aee03aa016c18b058a04dc1aa802d058e0092016c1a306aa190c1fb823d0aee218c409802d027e0fbc816829a827f04fc2c88224826f062c1aa8863079e19f40c980250c8615dc579860f094214a47c7850b1f4a11ec56a85a702ae126409b82548327062c1aa83cf0cfa0b1431b82cb033e0b341b28391032618ba166c35507ee14a41e7867d078e0db40c98bd315de1634315847f1e1e12da165c0fb0016178c15b817e833f0d541e7867d07ee06747898372827f190c8758fa508f604fc27c8206827f190c23d8fa50a1614a427e82cb033e10cc09f42cb8c8611ec294850b09fa3e9404b85771d8a3e3c218828a858b0d54162875f058e068c01242c78c9a19546c242c583160d541da8ce71d8a155c2508edd0587009432a8586832714a403c418b831604340a88139857a05c2029c053089502fe662820919a1026e04d813909aa064c4f3409b8136054415f80bf02730f8412082c281370ef488f813916d63a6407d82e10c86009404d82bf02ff18e45274139877a447c74c8643004a04e415e817e858703ec170803b21310ace77c832a85430a846c742af9a1a0f2408f42ad8a22014c84e844a85570b84686864309510aa6224909c85370a6c6cd82111b1d0a9e13081f71b190a860b58da2853b365c1308db0853708e41308d8a8533427413ec4e30892424c572427999fe084467e40858a5206c404280e884df09bc6a54005883e0012130c41d0009097e231800484bb134c002425988de0012125c41b000909162128004848713240024241898e001211fc413000908e62088004846f103c002422b8816001210fc409000908562038004842310140024209880600120fdc429000907de211800482f30d4c0bc409f876a027a057c5e9015d00a6014823e832b14540ca41ef822208da02cc059048503262c08f468047032401141dd8be6004a0b9c15f186505ae20b800482cf05cc11c40e7875e05ac07384df06ed039e073864d02cd076e01d82e121ea002a03cc47b09da3ebc0bd8078835309dc2ba829305821b94371873b0bee06a20dec26307260ed41bd419b833622820dac529048106b6232800481df1bbc45b8c81018603bc42441a5857a22da0cfc43515f1000e001819e833722542f5886e831f193c00241778b7a00120b9c1b502e5037606e800482eb004c33e83ce81f303e4090415d82ba00120b9c1ad1909057e154850f052104de019906708622be209ac5731139) (q (ReplayFast.packedGroup 6 0x632006c1871f620034195834b01d21a1a006c63d1e1e00341818070801b061c0068fa31f4a07040658bca8037003c76f40138026006c1ad8059006d006e02e801b0d0100de009805f030e0154317401b80fe004c0cb805d030e19c4339801b0166027c0338037224e0ff4572409f807a074a01bc48100ce1f2401b8165069a2af200dc01300ba14a42878671030e11ec10690b50c42189431e89eb21263ec400d81c7085a39bc18b82310be901fe025801280cf004c02f818700ab0bcc02a83dc802701740138013030e1a0c1a58093038d01761a6805d00ce036c009868f0c5e0b240a881bf01260a2413485f5038a00441cc813280cf01740338fb1004e061c25e863b00fe004c7c68b27012602d2033c05d030e0cac31d863d00ce01fc3ba809e80ff05f406d40678026036a02ed0eb00ba0d1c03f862e80bb3f7c0c38298803f007c84e8187068e063425e863b07b20174838868080bb050c0b94055830e14a41a3818d097213dc27984bd0532054c1ec8c0105ea3f3c02a83470bea0174190831f00ce024c0b183c70bb501764c8832506d21a042e6805c813f2dc4007825480ff143c84e40598a52061c1a588df212a3eba021c3af03d500d6110822303e900a605480bb0262062c0044027831604c200cc00f0b81005e04f80ff0472384a008ce2d1c92087c670400f801e00442c185810afa15fc0138d610032005c1248fb1017e00a406682df1f5a00d42fd8a3102e6308c7418680806b029c66740178b0600440138d61001e16042be857f0a96005c6ff8e1d1ca2379401a905f0d9a17dc02183fd0606348c76c80588087003c00880270afa005c6ff857f1ca2160c6b085811c3a00d482f86cd0bee3794718806108aa3edc021405980b2001466740178b0600440138d61001e16042be857f0a9615a412983fd00fe03ec76c8017051e0a5c07a809b0965005e13b80170da21cf436685f701e6115471985fb1fd503ce6ef82111bc101fe2b4857f0afa1604008800f004e160c6b08277002e1b4437386cd0bee152c12983fd1db2168c16085fb1c6611546f34017802e084c6bb8df080870a3c7c38e4e803300440138581003209247d880431c450066013800f0022006200bc035002e01fc82f82771ca103366f88df9043e32ba00cc5831ac216042bf85691c4637a46ac8035042e1b342fb857f1cae15f472985831ac207fc2a585691f5a39542ce85c500b20064693860d0606396471b8e010aed018e2fd8dba804f009c03181310a1a16042be857f0262097412081db0516226a031c063001e03340ba84770cfd0336031847704e1018e0798093022a018c2a583fd0492003c2c18581079e11dc13d8df71bfa376c6e487f31a35018e2a580f307fa15f42bf80631c86084413940638afa1604007802701e609242a583fd020a018c23b80951f5a066c72082111c4d018e2bf857d001e009c0798249020a018c24181a7019a11dc2ed40638afa160400780f30a960ff40318dfb042237d2031c57d01e6092434080631bd60a3c14a8f871cc9018e2be85810b0603cc124854b07fa37ac7158e451baa018c22a41058262004c04981050d1209ec7044105802643ca079c0f31f62160406e4027804e16042a5810504920ff46b882111add04160828c8b000a35ba082cfb101b903ce007854b02050286050809d08a1018e01a8558804f089c00785830b0215f40138105044e094c68580fb08f2143403183d101e504162a5800f0b06094c1fe858104f2003c2c1825301f611e428685810afa018c079809b096603ec007857d08f215fc04a80cc81e73ddc7788450819b3eb4340813d06ba3ae204ac3b5078e3eb475c4027804e0a4c068800f0b0603ec2c0857f058e00942bb826b1f5a0c142e483bb020a064436c85fb1e2e364c40e8d66804f0a4c068854b044e003c2c1825307fa03ec23c85810afa009c04a8ed90549025615e826d01a203ec0c884430a7d009e6c88d9d1d223592007c0950afe15f42c18251004e0334830824701e6153c2b48005194632ac6438cdb006a121c1f487070bee0164082800f19b20c147678db4819b0254002809504a2160c2bf85691912033464d40f3812a001404a802720b609442c1857d0afe15a463a8c79019a31ea04ac02720b61604079809501e6009c12385830b0215f42a68d911aba35bc13b858f1ece364a079c2510b02323a013c1110b0203cc1288cb10afa160c0838e131b96009c32986cd0bee182c7d68e14822316040798251047e323a083c2471bba094411f8ca481e7001412885830afa15fc2b482111942331466080cd806a194c2438d0e805300a470e40a78222387a034c2471f5a0a92014ce31043e3332008c069002200a445081ad0afa16042c18d91014e26dc13b8d5c814f004401488a10afa160422f8151035a113405385410afe033475b892715460e3c14686c10eba428c75a8a9714620a2c24f81570016033e121800880d315f42c0845f002200a445081ad089a160c2bf854b0ad2092c1048107019e01a407983fd1b3903ce1258c96819f357c1fe830318e901a6053803504ee20744db86d3019a3adc386892715460fa43a790a080531604008857d08be11342c1854b01f6374c6a980690bba00a46ae8d8b04ee08dc4db8c8f08ae07bc67e4029805208246488d5f049207bc6b881a919fd) (ReplayFast.packedGroup 6 0x333c65480ab1999020e02480fb1c6232f47198b5f1bc1007e122822b014a330c65080ab1981000e0248121005201f407c8009000606ac1158166800f007c02480068073024c033401f809200e400f407d8092010c02982ae80df11ec05740678152002201ec2391725001607681fb0009008e2d48018800f0a6c00382ae800b03b40028d8e802f003c1f88029001a11ec234808f00ce017c031400d80a6008c006808300e20f841aa8017036e027c124824f1f5a067417f8095005a03d443a819b10de37b41498d2a802f020c006805300e2003c1f884bd15e6008c03e808d015a00f4045802d1142005c35f819b02ee196c72d4017914201bc43080170ba6097444c408b811608446f9408b87e2085405b4083807a003c1f880530046027c1288249015a006c057801900ca05ec04184e30b4a02440638025011602843408671058d027e01e800f07e20a6a046c56b0119022e210814e80c7014c06384af016500f601e83ef1d2a0324006800f07e215dc5e880ea801f0244045800d001e01d4031805d06aa03241f78e95026d018e045800f00ea024402e90c90052018c21f828700a6008c04f80910116003c03a805d019243241f7854b07fa00a4031843f00be10c422e80bf01ea153c833800d025e02ec767829f17a2095205dc0bb04ba26ea05fc015084205042ed405d80b2017423d8077886201da05dc1f90bfe17ec71c409f801e0f840c0911f029a025c1ae847b013e1a02007c00f0176424c05f83fd058617c41a99126817f014c23d8eff036e0f5205dc29b001f003c2e085a90036094401286551af902e6014807a800f014c0038042816f08e46f740b38052075475d40af80a6006400d82d4815b006400d84e8814f00a403140999d2a03aa003c0c5000d025e14c8006811f237c003408d95ca001a043c1af000d02160778006810706d40034081812e001a03fc1b1000d01ee84e800680ef081c00340718452001a033c373000d018e7d1800680bb43ac003405b9f32001a02ccfa5000d015e7bc800680a714a400340518a16001a027c52b000d013633e8006809311dc00340458a72001a021c537000d010629a8006806b14cc00340298a1a001a011d0d1000d007e00f8d990422363200fc22b02d6362a008cf131fe1001e09181e30022001c014801f026203941b5903703c2146c06186ef161205140118035023208cc2e38f8707de08940508256806b007c0988b09028a1bbc061851b01ca0234020808f0b8e4092011c011003e04c481b836b004600d2020cb09028a0784043811501b100d60038151003e04c40728271045a18bc73185ff1cd1008e0268011803e008c008801f01ca01ea008c03502a204a415d801102e1001e00380338b560062003c007003e04c40498251001e03942e085a50cfe0104019816100c60f3c13d4041803e039433f83cf006900ce003800f04a2170400d805680630ecc7428ff4802301140dc801f02620144006811a800f007c098800721c2001c0088031006604341a4834f049a06e40248029003e039402781250abe2dcc36282030082010a027c10d001100ce0dc803302c10126014801f01ca056c1a4834f06aa07f40f280e703bd00ce0a8803305620d3c1aa81e716e60872019c151003e03940c482b10415001e0188151038a00c40a8801f01ca016c0088031065e00cc2e78049037204a401480070b2901262be824d00b100ce00f8131049a354a018c011003e04c4018824d1aa6054400f80e50092062401982bb14f500ce014801f01ca01240ad80110262205c071835503ca07f40ef80e7037200cc33a404982e20044126800f006205442e980331baa09d467b801f026217042d285a9054a044c0244033803e039433f40318afa007c07280331782179c2e590ff006100ce00f80e500662e8c01a40339eaa2ed2008c01f0262014c1298033009e004402e828104fe086c08c803504660b3c03b405d803e03945738afd0b9600c601880348023013c029871f003e0394342813104a601741408121023210f482d82690021018e70682951bb50176029801f01ca01bc0814059803e03940988ae904ce05b2029c253009e007c09882710b0605442e085a500c636da027c01f01ca43ca026c01f21c204c2025c5cf009900e62d485dc806b04a40a8804b02a204a401c8035008a00a400f8131057607640b881cd0182051c0dc816f040a0262025c2b502c100e602280290252076409d803903c5012666e8e53046e3912022c01f01f900d601480348047008c0984039870a0382009c39505da004a00fc01f01f6036c34380810cfd007e07d80db0d0e19fc00f80d6804f094c12d80452215007e07d801f0cfa009a00fc04901f603d433e80fb003e009e147804e803f19f402485f502a209940698d0680273bbc7a983f5016e049c7c18015030a014a006c059001a02b4013400d80b2017c0068013030e14a429a804b01660d340c68abd216a2b9401c801f09e6020c057843f00aa0a6a02cc0590096061c02a815102ee01645fe81f280b30164875802680b300340c3805908f20ab484e82a90382071c05c80cb0c7a2f2c7874059801a061c14c8478801b003429e80b300b2024c0874059801a1a3a02ac34d001e006c06f85c0801b061c00684bd00aa006c05e4055830e00de0428093004d00360c3800d069a))) (q (q (ReplayFast.packedGroup 5 0x34003809306aa0f3c120803a800f004403580150026001a00ac355009e004c008800d0392071c1e78127006a068403980bc80270044006834b038e0f3c0098035017a100477c80308027004c1a581c9171a38a402381c7024e05942478183002a3fd41b280b2800f004400680011df200e401680068027003400880b51df201aa008c01100260d2c01980308027008c00683550002004400c8fad0b560254010802d026a391c11f8cde80230034321834b1fea07240e38393064638a4013400d8022007c1aa80ad015e00642d5848100de0004006801304a6457c0e44011902e004200fc081004a003400783f100a6014400f847b2062023c0db86bc804b0d5402f80530392071c0c28049003e0e442b38029016601ec2568025016a0d9c0994049838e06140e4812700be014c1d2804902aa01da024c165008e0012012c1c9038e06142b381530722061c02f802500c60262012c1d500a602d40ae84ad096a0104075810b014500460008e29002200b40cd40118002009431b8010804b0d440008acf01ea0f3c0268e290bea007c0128af30ac2345432d8d2a804b0d441e7804d0bea007c705865d0cb639740ce8e668043190c024802480230d44161801107c203d42b0808106a2007c0ce813e802300447148048802338a4008802d0269004600f800d06a20f3c053804100a6015c1c88ec506ce30241b68acf01ea0134431801f038e061400884fd08fe18ac010405780ae17d41a886551c05015e1a885bb058501261f9863901ee075c4ee401f80fa01c402f801f07da00040ab805100f20d4c0e1806500ea012401a8431087e13f4248847d05fa005435a8681102e2b3c07a404980fa01e400080171a1a0124028805b00ae205c07a8561033d01f600f8ad1032a10f403f407982ae07241a8868100e101de031807880e30d4c028807b00923a6c6868db104723682024c00102ae0d4c74d804901723434127872505fe002c6b184a50049012600f81571d36070c127806505fe01d4314848d032601dc02d401f82ae014477f84eb008a127431486810092055c1a981c300ca007c4088acf1c520682030c681008901260ab8353039100e61708071001500862b0813e800f190c2b98006803f01440a58198800f001c663823919a9001e11f81fb1c79000601c800080070e0c2c940018092047c0248007024200a4021805300fa02f402b8447013a034407d8fad003216ac001824d01160084147801f00020184122822b198632846608601020101860248d61010608fc0308ca8811701240038121005201f405e80190b563eb40218053088e0c3400fc04901f6007c6b08083047e) (ReplayFast.packedGroup 4 0x1606e80230009000e0008033000600c400d83bf048202a4170801d0011000e000801f112a000400d884b001e21e4428852711420ad44378035067a02c4001816900ce000400580d10cc200c44508177006e009c006802100d200aa01bc00100b2090444e40358002212c04488a2801f0004428801b114200d445182bb001e218201ac001003622840188bf9022d00ce005801b077e00a4030401f8002007c00d40318002097444d400f80020e643bc88a1056a003c43781bb04c60864197804b0509007e377801e8037006c016c00700cd00ae5cc803f0009009e00681c0804b001c042400f857e00aa005c00b00a6003c559400b8002014c005800f1139002e0008027004a014c00780870015003e0078024804f014c0128013057a132c4e240258002014c12082e0804300340e3401f822e228200dc0011105004600080111141006615c80010576228200ac2e10027001c0044011939a0ae453c400f800e033a006c00d07e2003c686400d8022017c0498007001a00d4020801705c2005413784a9053600f400981c3069a190a00ac093002e001c170801b0951004e21884fd007e0f7a006c0370026006c0064013800e024c01b84a905c10046049809700220d34084801100aa0d340e1829b1a221d7a008c00705550036686818e800f)) (q (ReplayFast.packedGroup 3 0x6c00a8001004e3a2437e80070706004c004800b142e332422d8a31001a0062000c001002629e2000c01300160024014868102ee09040008017003a269c75b800f03d20044002802b00da017474a4011802a007c6818b230046090413c843f0042000402e80c8800f009405480110012001c48e40258036004449b401980322732008c0250dde0042012c0a900490046008801b003a269a006c00d005e293a00ac015005a299200ac01b1549002e014800a8003000400a40038136000a015c00101e1009e3e5800280432fcc001401f81aa000a00ec2bd0005006e15f80028017002c022400f8016010a006c4d50005) (ReplayFast.packedGroup 0 0x15200040018008800300040168959003625cc000c0a90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24362 : (runProg 6 (evenMask 217) (s24362,get4 s24362 0) p24362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4498 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1817 u103 103),Z6518,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u24 Z2850 24),(R Z7711 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4855 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1140,(R (R Z5766 u100 100) u103 103),Z1140,Z1140⟩,⟨(R u109 Z2122 109),Z6766,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z357,Z5109,Z357,Z357⟩,⟨Z1358,Z6064,Z1358,Z1358⟩,⟨(R u45 Z2332 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3618⟩,⟨⟨Z545,Z5425,Z545,Z545⟩,⟨(R u29 Z1502 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4062⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨(R u84 Z924 84),(R (R Z5628 u103 103) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1834,Z6560,Z1834,Z1834⟩,⟨Z2978,Z7745,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4900 u63 63) u120 120) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2188 u108 108),Z6797,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3353⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5155 u100 100),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1404,Z6108,Z1404,Z1404⟩,⟨(R u45 Z2384 45),Z7146,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3690⟩,⟨⟨Z564,Z5457,Z564,Z564⟩,⟨(R u93 Z1535 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4741 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1966 102),Z6606,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7787,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z287,(R (R Z5001 u63 63) u127 127),Z287,Z287⟩,⟨(R u24 (R Z1224 u20 20) 24),Z5962,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2241,Z6851,Z2241,Z2241⟩,Z3458⟩,⟨⟨Z478,(R Z5218 u120 120),Z478,Z478⟩,⟨(R u60 Z1432 60),Z6158,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2490 49),(R Z7291 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3821⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5494,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6382,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4812 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,(R Z5726 u103 103),Z1065,Z1065⟩,⟨Z2035,Z6676,Z2035,Z2035⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7840,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z328,Z5049,Z328,Z328⟩,⟨Z1323,Z6016,Z1323,Z1323⟩,⟨(R u109 Z2313 109),(R Z6880 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3517⟩,⟨⟨Z508,(R Z5287 u103 103),Z508,Z508⟩,⟨(R u93 Z1486 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3974⟩,⟨⟨(R Z719 u80 80),Z5537,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1712,Z6428,Z1712,Z1712⟩,⟨Z2778,Z7597,Z2778,Z2778⟩,(R Z4390 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4538 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5582 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R Z6530 u64 64),Z1822,Z1822⟩,⟨(R Z2861 u64 64),(R Z7726 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4862 u100 100),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1145 u88 88),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z6779 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u24 Z365 24),(R Z5119 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1369,Z6072,Z1369,Z1369⟩,⟨(R u45 Z2339 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3633⟩,⟨⟨Z550,(R Z5433 u100 100),Z550,Z550⟩,⟨(R u29 Z1507 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4678 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z957 u20 20),(R Z5639 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1838 44),Z6570,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2991,Z7760,Z2991,Z2991⟩⟩,⟨⟨Z261,(R Z4917 u120 120),Z261,Z261⟩,⟨(R Z1199 u88 88),Z5845,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2199 44),Z6810,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3372⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z6116,Z1409,Z1409⟩,⟨(R u109 Z2409 109),(R Z7162 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3759⟩,⟨⟨Z573,(R (R Z5465 u100 100) u103 103),Z573,Z573⟩,⟨(R u29 Z1555 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2604 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4750 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1025 84),Z5700,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u102 Z1971 102),Z6616,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z3051 u127 127),(R Z7793 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z5011 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1281 93),Z5978,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2251 44),(R Z6855 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3464⟩,⟨⟨Z489,(R Z5231 u120 120),Z489,Z489⟩,⟨(R u84 Z1444 84),Z6182,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2505 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3854⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5501,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1654 u88 88),Z6388,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2713 113),(R Z7521 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4819,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5736,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2039,Z6694,Z2039,Z2039⟩,⟨(R Z3179 u64 64),(R Z7850 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z334,Z5058,Z334,Z334⟩,⟨Z1335,Z6024,Z1335,Z1335⟩,⟨(R u109 Z2317 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3550⟩,⟨⟨Z512,(R Z5299 u120 120),Z512,Z512⟩,⟨(R u93 Z1490 93),Z6254,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,(R (R Z7408 u16 16) u80 80),Z2522,Z2522⟩,Z4002⟩,⟨⟨Z724,(R Z5545 u100 100),Z724,Z724⟩,⟨(R Z1737 u38 38),Z6438,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2787,(R Z7611 u64 64),Z2787,Z2787⟩,(R Z4407 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4558 u100 100) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),Z5601,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u44 Z1826 44),Z6538,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2928 113),Z7735,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4879 u103 103) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u24 Z1149 24),(R (R Z5784 u100 100) u120 120),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2179,(R (R Z6784 u16 16) u80 80),Z2179,Z2179⟩,Z3320⟩,⟨⟨Z380,Z5127,Z380,Z380⟩,⟨Z1382,Z6088,Z1382,Z1382⟩,⟨(R u109 Z2359 109),Z7086,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩,⟨⟨Z556,(R Z5439 u120 120),Z556,Z556⟩,⟨(R u93 Z1527 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,(R (R Z7448 u16 16) u80 80),Z2575,Z2575⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4702,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z967 84),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u102 Z1951 102),Z6584,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2996 u124 124),Z7771,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z276,(R Z4956 u100 100),Z276,Z276⟩,⟨(R u24 Z1205 24),(R (R Z5856 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2233,Z6839,Z2233,Z2233⟩,Z3382⟩,⟨⟨Z455,(R (R Z5182 u63 63) u127 127),Z455,Z455⟩,⟨Z1414,Z6136,Z1414,Z1414⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3765⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1567 29),Z6350,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2614 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4783 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u102 Z1975 102),Z6624,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7809,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z300,(R (R (R Z5020 u63 63) u100 100) u127 127),Z300,Z300⟩,⟨(R u93 Z1293 93),Z5994,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2255 44),Z6860,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3491⟩,⟨⟨Z498,(R (R Z5257 u63 63) u127 127),Z498,Z498⟩,⟨Z1451,Z6196,Z1451,Z1451⟩,⟨(R u113 Z2509 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3873⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5514,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6408,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2736,Z7534,Z2736,Z2736⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4828 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1098 24),(R Z5743 u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2050,(R (R Z6716 u16 16) u80 80),Z2050,Z2050⟩,Z3195⟩,⟨⟨(R Z348 u103 103),Z5071,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,Z6034,Z1348,Z1348⟩,⟨(R u109 Z2321 109),Z6950,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3572⟩,⟨⟨Z524,(R Z5308 u120 120),Z524,Z524⟩,⟨(R u93 Z1494 93),Z6262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4022⟩,⟨⟨(R Z748 u16 16),(R Z5560 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,(R Z6446 u64 64),Z1765,Z1765⟩,⟨(R (R Z2835 u120 120) u127 127),Z7689,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z920 84),(R (R Z5613 u100 100) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1830,Z6552,Z1830,Z1830⟩,⟨(R u60 Z2958 60),(R Z7740 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4887,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1167,Z1167⟩,⟨(R Z2184 u108 108),(R (R Z6789 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3337⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5142,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7126,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3651⟩,⟨⟨Z560,Z5452,Z560,Z560⟩,⟨(R u93 Z1531 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4718 u63 63) u120 120) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,(R (R Z5662 u63 63) u127 127),Z979,Z979⟩,⟨(R u102 Z1957 102),Z6592,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u60 Z3009 60),Z7782,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4969 u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1215 24),(R (R Z5868 u63 63) u127 127),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2237 u108 108),Z6845,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3451⟩,⟨⟨Z471,(R (R Z5192 u63 63) u127 127),Z471,Z471⟩,⟨(R u60 Z1420 60),Z6148,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7199 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3800⟩,⟨⟨Z594,(R (R (R Z5487 u63 63) u103 103) u127 127),Z594,Z594⟩,⟨(R u93 Z1590 93),Z6366,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2626,(R (R Z7484 u16 16) u80 80),Z2626,Z2626⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4803 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),(R (R Z5713 u100 100) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1987,Z6662,Z1987,Z1987⟩,⟨(R u60 Z3067 60),(R Z7817 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z315,(R Z5038 u120 120),Z315,Z315⟩,⟨Z1310,Z6006,Z1310,Z1310⟩,⟨(R u44 Z2260 44),Z6874,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3500⟩,⟨⟨Z504,(R (R Z5267 u63 63) u127 127),Z504,Z504⟩,⟨(R u29 Z1473 29),Z6212,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3877⟩,⟨⟨(R Z692 u16 16),(R (R Z5520 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2768 102),(R Z7565 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z4370⟩⟩,⟨⟨⟨Z141,(R (R Z4837 u63 63) u127 127),Z141,Z141⟩,⟨(R u24 Z1111 24),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6743,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z3208⟩,⟨⟨(R Z352 u103 103),Z5100,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,Z6046,Z1354,Z1354⟩,⟨(R u109 Z2325 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3594⟩,⟨⟨Z541,Z5420,Z541,Z541⟩,⟨(R u93 Z1498 93),Z6280,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z4045 u63 63) u127 127)⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6500,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7697,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4454 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4510 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5576 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,Z6520,Z1819,Z1819⟩,⟨(R u24 Z2853 24),Z7719,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4858 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,Z6770,Z2133,Z2133⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u24 Z359 24),(R Z5111 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1359,Z6066,Z1359,Z1359⟩,⟨(R u45 Z2333 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3619⟩,⟨⟨Z546,(R Z5427 u120 120),Z546,Z546⟩,⟨(R u29 Z1503 29),(R (R Z6295 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2552 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4670 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z5631 u63 63) u103 103) u127 127),Z926,Z926⟩,⟨(R u44 Z1835 44),Z6562,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2979,(R Z7747 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4903 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1196 u88 88),(R (R Z5833 u103 103) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,Z6801,Z2189,Z2189⟩,Z3357⟩,⟨⟨Z406,(R (R (R Z5156 u63 63) u100 100) u127 127),Z406,Z406⟩,⟨Z1406,(R (R Z6110 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u45 Z2386 45),Z7147,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3691⟩,⟨⟨Z565,Z5458,Z565,Z565⟩,⟨(R u93 Z1536 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2591 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4743 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1019 84),(R (R Z5692 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1967 102),Z6608,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7788,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z5004 u103 103),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z5970 u16 16) u80 80),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6852,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3460⟩,⟨⟨Z483,(R (R Z5221 u63 63) u127 127),Z483,Z483⟩,⟨Z1440,Z6162,Z1440,Z1440⟩,⟨(R u49 Z2491 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3823⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5495 u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1639,Z6383,Z1639,Z1639⟩,⟨Z2681,Z7492,Z2681,Z2681⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4815,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z5730 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2036,Z6680,Z2036,Z2036⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7841 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z329,(R (R Z5050 u63 63) u127 127),Z329,Z329⟩,⟨Z1327,Z6018,Z1327,Z1327⟩,⟨(R u109 Z2314 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3545⟩,⟨⟨Z509,(R (R Z5288 u103 103) u120 120),Z509,Z509⟩,⟨(R u93 Z1487 93),Z6238,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3990⟩,⟨⟨(R Z720 u80 80),(R Z5538 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1734 u38 38),Z6432,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2779 102),Z7599,(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1823 44),(R Z6532 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2893,Z7728,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4864 u100 100) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1146,(R (R Z5775 u100 100) u120 120),Z1146,Z1146⟩,⟨Z2156,(R (R Z6780 u16 16) u80 80),Z2156,Z2156⟩,Z3317⟩,⟨⟨Z366,Z5121,Z366,Z366⟩,⟨Z1374,Z6078,Z1374,Z1374⟩,⟨(R u109 Z2356 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635⟩,⟨⟨Z551,(R Z5435 u103 103),Z551,Z551⟩,⟨(R u29 Z1508 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2556 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z958 u20 20),(R (R Z5642 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u45 Z1886 45),Z6572,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2993 u124 124),(R Z7762 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z268,(R (R Z4920 u63 63) u127 127),Z268,Z268⟩,⟨Z1200,(R (R Z5846 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2209,Z6813,Z2209,Z2209⟩,Z3373⟩,⟨⟨(R u65 Z441 65),(R Z5174 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z6118,Z1410,Z1410⟩,⟨(R u109 Z2412 109),Z7167,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3762⟩,⟨⟨(R u44 Z574 44),(R Z5466 u100 100),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1556 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2605 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4194⟩⟩,⟨⟨⟨Z87,(R (R Z4767 u63 63) u127 127),Z87,Z87⟩,⟨(R u84 Z1029 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u102 Z1972 102),Z6618,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u60 Z3054 60),Z7803,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u102 Z292 102),(R Z5015 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1286 93),Z5980,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6857,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3467⟩,⟨⟨Z495,(R (R Z5234 u63 63) u127 127),Z495,Z495⟩,⟨Z1445,Z6184,Z1445,Z1445⟩,⟨(R u113 Z2506 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3861⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5502 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),Z6390,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2714 113),Z7522,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2047,Z6696,Z2047,Z2047⟩,⟨(R Z3181 u64 64),(R Z7851 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z340,(R Z5065 u103 103),Z340,Z340⟩,⟨Z1337,(R Z6026 u64 64),Z1337,Z1337⟩,⟨(R u109 Z2318 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3563⟩,⟨⟨Z518,(R (R Z5302 u63 63) u127 127),Z518,Z518⟩,⟨(R u93 Z1491 93),Z6256,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4006⟩,⟨⟨(R Z745 u16 16),(R (R Z5547 u100 100) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u102 Z1755 102),Z6440,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2797,(R Z7626 u64 64),Z2797,Z2797⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4560 u100 100) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u20 20),Z5606,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u44 Z1827 44),Z6540,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2933 113),Z7736,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4881 u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u24 Z1154 24),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2180,(R (R Z6785 u16 16) u80 80),Z2180,Z2180⟩,Z3323⟩,⟨⟨Z383,(R (R Z5137 u63 63) u127 127),Z383,Z383⟩,⟨Z1383,Z6090,Z1383,Z1383⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7099,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3644⟩,⟨⟨Z557,Z5441,Z557,Z557⟩,⟨(R u93 Z1528 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4706 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z968 84),(R (R Z5652 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u102 Z1953 102),Z6586,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2997,Z7772,Z2997,Z2997⟩⟩,⟨⟨(R u102 Z277 102),Z4959,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1209 24),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2234,Z6840,Z2234,Z2234⟩,Z3384⟩,⟨⟨Z459,(R (R Z5186 u63 63) u127 127),Z459,Z459⟩,⟨Z1416,Z6138,Z1416,Z1416⟩,⟨Z2469,(R (R Z7191 u16 16) u80 80),Z2469,Z2469⟩,Z3793⟩,⟨⟨(R u44 Z581 44),(R Z5482 u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1580 93),Z6358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5709 u100 100) u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u102 Z1976 102),Z6656,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u60 Z3061 60),(R Z7811 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z308,(R (R Z5032 u103 103) u120 120),Z308,Z308⟩,⟨(R u93 Z1299 93),Z5996,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6862 u64 64),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3495⟩,⟨⟨Z499,Z5263,Z499,Z499⟩,⟨(R u84 Z1453 84),Z6198,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2510 113),Z7323,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3874⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5515,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6410,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2749,Z7552,Z2749,Z2749⟩,(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4830 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1106 24),Z5745,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2053 u38 38),(R (R Z6733 u16 16) u80 80),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3197⟩,⟨⟨(R Z349 u103 103),(R (R Z5072 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,Z6038,Z1349,Z1349⟩,⟨(R u109 Z2322 109),Z7004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3575⟩,⟨⟨Z528,(R (R (R Z5309 u63 63) u120 120) u127 127),Z528,Z528⟩,⟨(R u93 Z1495 93),Z6270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4034 u120 120)⟩,⟨⟨Z750,(R Z5561 u103 103),Z750,Z750⟩,⟨Z1770,Z6494,Z1770,Z1770⟩,⟨(R (R Z2836 u103 103) u120 120),Z7691,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z921 84),(R Z5615 u100 100),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1831,Z6554,Z1831,Z1831⟩,⟨(R u60 Z2959 60),Z7742,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z218,(R (R Z4888 u63 63) u127 127),Z218,Z218⟩,⟨Z1186,(R (R Z5824 u103 103) u120 120),Z1186,Z1186⟩,⟨(R Z2185 u108 108),(R (R Z6790 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3339⟩,⟨⟨(R Z402 u88 88),Z5146,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1395,(R Z6098 u64 64),Z1395,Z1395⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7127 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3682⟩,⟨⟨Z561,(R (R Z5453 u63 63) u127 127),Z561,Z561⟩,⟨(R u93 Z1532 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2587 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4730 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R Z5666 u100 100),Z980,Z980⟩,⟨(R u102 Z1961 102),Z6594,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3041,Z7783,Z3041,Z3041⟩⟩,⟨⟨Z284,Z4972,Z284,Z284⟩,⟨(R u24 Z1216 24),(R (R (R Z5871 u63 63) u120 120) u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2238 u108 108),(R Z6847 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3452⟩,⟨⟨Z472,Z5208,Z472,Z472⟩,⟨Z1425,Z6152,Z1425,Z1425⟩,⟨(R Z2485 u80 80),(R (R Z7200 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3811⟩,⟨⟨Z599,(R Z5490 u120 120),Z599,Z599⟩,⟨(R u93 Z1591 93),Z6368,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2628,Z2628⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4805 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5715 u100 100),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1996,Z6664,Z1996,Z1996⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7837,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z320,(R (R Z5041 u63 63) u127 127),Z320,Z320⟩,⟨Z1317,Z6008,Z1317,Z1317⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6875,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3501⟩,⟨⟨Z505,(R (R Z5269 u100 100) u103 103),Z505,Z505⟩,⟨(R u29 Z1483 29),Z6218,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2514 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3878⟩,⟨⟨(R Z694 u16 16),(R Z5522 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2769,(R Z7587 u64 64),Z2769,Z2769⟩,Z4374⟩⟩,⟨⟨⟨Z159,(R (R Z4848 u63 63) u127 127),Z159,Z159⟩,⟨Z1114,(R (R Z5752 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u109 Z2110 109),Z6745,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3209⟩,⟨⟨Z353,(R (R Z5101 u63 63) u127 127),Z353,Z353⟩,⟨Z1355,Z6050,Z1355,Z1355⟩,⟨(R u109 Z2326 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3613⟩,⟨⟨Z542,(R Z5421 u100 100),Z542,Z542⟩,⟨(R u93 Z1499 93),Z6282,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R Z774 u80 80),(R Z5568 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6502,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u24 Z2844 24),Z7700,(R u24 Z2844 24),(R u24 Z2844 24)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4516 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5579,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1820 44),Z6522,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u24 Z2856 24),Z7720,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4860 u100 100) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1143 u88 88),(R Z5769 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,Z6771,Z2136,Z2136⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z360,(R (R Z5114 u63 63) u127 127),Z360,Z360⟩,⟨Z1360,Z6068,Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3620⟩,⟨⟨Z547,(R (R Z5430 u63 63) u127 127),Z547,Z547⟩,⟨(R u29 Z1504 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2553 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4671 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z5633,Z934,Z934⟩,⟨(R u44 Z1836 44),Z6564,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2989,Z7754,Z2989,Z2989⟩⟩,⟨⟨Z244,Z4910,Z244,Z244⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2197 44),Z6808,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3359⟩,⟨⟨(R u1 Z408 1),(R Z5166 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R (R Z6112 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u45 Z2395 45),Z7148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3756⟩,⟨⟨Z567,Z5462,Z567,Z567⟩,⟨Z1553,(R (R Z6340 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2602 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4744,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1023 84),(R Z5694 u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u102 Z1968 102),Z6612,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3049 u124 124),(R Z7790 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u102 Z289 102),Z5005,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1254,Z5974,Z1254,Z1254⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6853,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3462⟩,⟨⟨Z486,Z5229,Z486,Z486⟩,⟨(R u84 Z1441 84),Z6170,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2495 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3829⟩,⟨⟨(R Z615 u108 108),(R (R Z5498 u63 63) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1645,Z6384,Z1645,Z1645⟩,⟨(R u49 Z2682 49),Z7513,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4816 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2037,Z6690,Z2037,Z2037⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7845 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z331,(R (R (R Z5053 u63 63) u120 120) u127 127),Z331,Z331⟩,⟨Z1329,Z6020,Z1329,Z1329⟩,⟨(R u109 Z2315 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3546⟩,⟨⟨Z510,(R Z5290 u103 103),Z510,Z510⟩,⟨(R u93 Z1488 93),Z6242,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3994⟩,⟨⟨(R Z721 u80 80),Z5540,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1735 u38 38),Z6434,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2780 102),Z7607,(R u102 Z2780 102),(R u102 Z2780 102)⟩,(R Z4405 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4550 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5586 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z6534,Z1824,Z1824⟩,⟨(R u49 Z2895 49),(R Z7729 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z178,(R (R (R Z4867 u63 63) u100 100) u127 127),Z178,Z178⟩,⟨(R Z1147 u88 88),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,(R (R Z6782 u16 16) u80 80),Z2170,Z2170⟩,Z3318⟩,⟨⟨(R u24 Z369 24),Z5125,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1377,Z6082,Z1377,Z1377⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7082,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3639⟩,⟨⟨Z554,Z5437,Z554,Z554⟩,⟨(R u29 Z1509 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4690 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z5645,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6578,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2994 u124 124),(R Z7765 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z270 u38 38),Z4932,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1203 24),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2230,Z6830,Z2230,Z2230⟩,Z3375⟩,⟨⟨(R u65 Z446 65),(R (R Z5177 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z6130,Z1411,Z1411⟩,⟨(R u109 Z2421 109),Z7170,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3763⟩,⟨⟨(R u44 Z575 44),(R Z5467 u100 100),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1564 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4198⟩⟩,⟨⟨⟨Z88,(R Z4774 u100 100),Z88,Z88⟩,⟨(R u84 Z1030 84),(R Z5703 u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u102 Z1973 102),Z6620,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7805,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z5017 u100 100) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1287 93),Z5986,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2253 44),Z6858,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3488⟩,⟨⟨Z496,Z5242,Z496,Z496⟩,⟨(R u84 Z1447 84),Z6190,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2507 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3866⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6394,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2731,Z7525,Z2731,Z2731⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4822 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R Z5739 u120 120),Z1095,Z1095⟩,⟨Z2048,(R Z6698 u64 64),Z2048,Z2048⟩,⟨(R Z3182 u64 64),(R Z7852 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z343,Z5068,Z343,Z343⟩,⟨Z1343,(R Z6028 u64 64),Z1343,Z1343⟩,⟨(R u109 Z2319 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3564⟩,⟨⟨Z519,Z5305,Z519,Z519⟩,⟨(R u93 Z1492 93),Z6258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4010 u100 100)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5550 u63 63) u100 100) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1756 102),Z6442,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2810,Z7627,Z2810,Z2810⟩,(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4574 u100 100) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),(R (R Z5607 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1828,Z6546,Z1828,Z1828⟩,⟨Z2946,Z7737,Z2946,Z2946⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z4882 u63 63) u103 103) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1155 24),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2182,(R (R Z6787 u16 16) u80 80),Z2182,Z2182⟩,Z3328⟩,⟨⟨Z386,(R Z5140 u103 103),Z386,Z386⟩,⟨Z1389,Z6092,Z1389,Z1389⟩,⟨(R u109 Z2361 109),Z7124,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3645⟩,⟨⟨Z558,(R (R Z5442 u63 63) u127 127),Z558,Z558⟩,⟨(R u93 Z1529 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2577 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4707 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z970 84),(R Z5659 u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u102 Z1954 102),Z6588,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2998 u124 124),Z7773,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z281,Z4961,Z281,Z281⟩,⟨(R u24 Z1210 24),(R (R Z5862 u63 63) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2235,Z6842,Z2235,Z2235⟩,Z3385⟩,⟨⟨Z460,(R Z5188 u120 120),Z460,Z460⟩,⟨(R u60 Z1417 60),Z6140,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2475,(R (R Z7197 u16 16) u80 80),Z2475,Z2475⟩,Z3794⟩,⟨⟨(R u44 Z585 44),(R Z5483 u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1581 93),Z6362,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5710 u100 100),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1983,Z6658,Z1983,Z1983⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7814 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z309,(R (R (R Z5035 u63 63) u103 103) u127 127),Z309,Z309⟩,⟨Z1304,Z5998,Z1304,Z1304⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6872,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3496⟩,⟨⟨Z500,(R Z5264 u120 120),Z500,Z500⟩,⟨(R u84 Z1456 84),Z6202,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2511 113),Z7344,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3875⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5516,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2756,(R Z7560 u64 64),Z2756,Z2756⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1107 24),(R (R Z5746 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2056 u38 38),Z6734,(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3205⟩,⟨⟨(R Z350 u103 103),(R Z5092 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1352,(R (R Z6042 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u109 Z2323 109),(R Z7026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3589⟩,⟨⟨Z531,(R (R Z5312 u63 63) u127 127),Z531,Z531⟩,⟨(R u93 Z1496 93),Z6272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4036 u120 120)⟩,⟨⟨(R Z771 u80 80),(R (R Z5562 u103 103) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1788,Z6496,Z1788,Z1788⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7692,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z922 84),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1832 44),Z6556,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u60 Z2962 60),Z7743,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4893 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1190,Z1190⟩,⟨(R Z2186 u108 108),(R (R Z6791 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3351⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5147 u63 63) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1396,Z6102,Z1396,Z1396⟩,⟨(R u109 Z2365 109),Z7137,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3684⟩,⟨⟨Z562,(R Z5454 u100 100),Z562,Z562⟩,⟨(R u93 Z1533 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4731 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,(R (R Z5668 u100 100) u120 120),Z988,Z988⟩,⟨(R u102 Z1962 102),Z6596,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z3045,Z7785,Z3045,Z3045⟩⟩,⟨⟨Z285,(R (R Z4978 u63 63) u127 127),Z285,Z285⟩,⟨(R u24 Z1217 24),Z5954,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2239 u108 108),Z6848,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3454⟩,⟨⟨Z475,Z5211,Z475,Z475⟩,⟨(R u60 Z1426 60),Z6154,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3813⟩,⟨⟨Z605,Z5492,Z605,Z605⟩,⟨(R u93 Z1593 93),Z6378,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u60 Z2645 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4808,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z5716 u63 63) u100 100) u127 127),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1999,Z6666,Z1999,Z1999⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7838,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z321,(R (R Z5046 u63 63) u127 127),Z321,Z321⟩,⟨Z1321,Z6012,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z6877 u64 64),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3505⟩,⟨⟨Z506,(R Z5271 u100 100),Z506,Z506⟩,⟨(R u93 Z1484 93),Z6220,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3879⟩,⟨⟨(R Z695 u16 16),(R (R Z5531 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2770 102),Z7588,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4378⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4852,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1131,(R (R Z5762 u100 100) u103 103),Z1131,Z1131⟩,⟨(R u109 Z2116 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3306⟩,⟨⟨Z354,(R Z5105 u100 100),Z354,Z354⟩,⟨Z1356,Z6058,Z1356,Z1356⟩,⟨(R u109 Z2328 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3614⟩,⟨⟨Z543,(R Z5423 u103 103),Z543,Z543⟩,⟨Z1500,Z6286,Z1500,Z1500⟩,⟨(R u113 Z2549 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z776,Z5570,Z776,Z776⟩,⟨(R (R Z1814 u100 100) u103 103),Z6504,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2846,(R Z7704 u64 64),Z2846,Z2846⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4526,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5580 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6528,Z1821,Z1821⟩,⟨(R u24 Z2859 24),Z7721,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z172,(R Z4861 u100 100),Z172,Z172⟩,⟨(R Z1144 u88 88),(R Z5772 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u44 Z2150 44),Z6774,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u24 Z363 24),Z5115,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1368,Z6070,Z1368,Z1368⟩,⟨(R u45 Z2336 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3632⟩,⟨⟨Z548,Z5432,Z548,Z548⟩,⟨(R u29 Z1506 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z5637 u63 63) u127 127),Z936,Z936⟩,⟨Z1837,(R Z6566 u64 64),Z1837,Z1837⟩,⟨Z2990,Z7759,Z2990,Z2990⟩⟩,⟨⟨Z247,(R Z4911 u100 100),Z247,Z247⟩,⟨(R Z1198 u88 88),(R (R Z5842 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2198 44),Z6809,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3366⟩,⟨⟨(R u65 Z434 65),(R (R Z5168 u103 103) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z6114,Z1408,Z1408⟩,⟨(R u45 Z2397 45),(R Z7151 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3758⟩,⟨⟨(R u44 Z569 44),(R (R Z5463 u63 63) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1554 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4747 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1024 84),(R (R Z5697 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u102 Z1969 102),Z6614,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7792,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z290,(R Z5008 u120 120),Z290,Z290⟩,⟨(R u29 Z1255 29),Z5976,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6854,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3463⟩,⟨⟨Z488,Z5230,Z488,Z488⟩,⟨Z1442,Z6178,Z1442,Z1442⟩,⟨(R u49 Z2497 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3830⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5499 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6386,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2708 113),Z7516,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4818 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R Z5734 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2038,Z6692,Z2038,Z2038⟩,⟨Z3158,Z7849,Z3158,Z3158⟩⟩,⟨⟨Z332,(R (R Z5056 u63 63) u127 127),Z332,Z332⟩,⟨Z1330,Z6022,Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3547⟩,⟨⟨Z511,(R (R (R Z5291 u63 63) u103 103) u127 127),Z511,Z511⟩,⟨(R u93 Z1489 93),Z6252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2521 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3998⟩,⟨⟨Z722,(R (R Z5541 u63 63) u127 127),Z722,Z722⟩,⟨Z1736,Z6436,Z1736,Z1736⟩,⟨(R Z2782 u120 120),Z7608,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4406 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4551 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z5593,Z883,Z883⟩,⟨Z1825,Z6536,Z1825,Z1825⟩,⟨(R u113 Z2921 113),Z7730,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4876 u103 103),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1148,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1148,Z1148⟩,⟨Z2171,(R (R Z6783 u16 16) u80 80),Z2171,Z2171⟩,Z3319⟩,⟨⟨(R u24 Z372 24),(R (R Z5126 u63 63) u127 127),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1380,Z6086,Z1380,Z1380⟩,⟨(R u109 Z2358 109),Z7084,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3641⟩,⟨⟨Z555,Z5438,Z555,Z555⟩,⟨(R u29 Z1510 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2558 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4691 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R (R Z5646 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6580,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R Z2995 u124 124),Z7770,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z275,(R (R Z4936 u63 63) u127 127),Z275,Z275⟩,⟨(R u24 Z1204 24),(R Z5853 u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2231,Z6831,Z2231,Z2231⟩,Z3378⟩,⟨⟨(R u65 Z447 65),(R Z5179 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z6134,Z1413,Z1413⟩,⟨Z2435,(R (R Z7173 u16 16) u80 80),Z2435,Z2435⟩,Z3764⟩,⟨⟨Z579,(R (R Z5469 u100 100) u120 120),Z579,Z579⟩,⟨(R u29 Z1565 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4776 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u102 Z1974 102),Z6622,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u60 Z3056 60),Z7808,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z294,(R Z5019 u100 100),Z294,Z294⟩,⟨(R u93 Z1292 93),Z5990,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6859,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3489⟩,⟨⟨Z497,(R Z5248 u100 100),Z497,Z497⟩,⟨(R u84 Z1450 84),Z6194,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2508 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3868⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5508 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6398 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2734,Z7533,Z2734,Z2734⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4825 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1096 24),(R (R Z5742 u63 63) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2049,Z6704,Z2049,Z2049⟩,Z3183⟩,⟨⟨Z347,(R Z5069 u120 120),Z347,Z347⟩,⟨Z1347,Z6030,Z1347,Z1347⟩,⟨(R u109 Z2320 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3566⟩,⟨⟨Z522,(R (R Z5306 u63 63) u127 127),Z522,Z522⟩,⟨(R u93 Z1493 93),Z6260,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4012 u100 100)⟩,⟨⟨(R Z747 u16 16),(R Z5559 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1762 u100 100),Z6444,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7688,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4576 u100 100) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),(R Z5610 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u44 Z1829 44),Z6548,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2952,Z7738,Z2952,Z2952⟩⟩,⟨⟨(R u1 Z195 1),Z4884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),(R (R Z5819 u103 103) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2183 u108 108),(R (R Z6788 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3335⟩,⟨⟨Z392,Z5141,Z392,Z392⟩,⟨Z1393,Z6094,Z1393,Z1393⟩,⟨(R u109 Z2362 109),Z7125,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3649⟩,⟨⟨Z559,Z5443,Z559,Z559⟩,⟨(R u93 Z1530 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4714 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z972 84),Z5661,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u102 Z1956 102),Z6590,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2999,(R Z7775 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4965 u63 63) u127 127),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1211 24),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2236 u108 108),Z6843,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3417⟩,⟨⟨Z465,(R (R (R Z5189 u63 63) u120 120) u127 127),Z465,Z465⟩,⟨Z1419,Z6146,Z1419,Z1419⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7198 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3799⟩,⟨⟨Z593,(R (R Z5484 u103 103) u120 120),Z593,Z593⟩,⟨(R u93 Z1582 93),Z6364,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4802,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5711 u100 100),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1984,Z6660,Z1984,Z1984⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7816 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z310,Z5036,Z310,Z310⟩,⟨Z1307,Z6000,Z1307,Z1307⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6873 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3498⟩,⟨⟨Z501,Z5266,Z501,Z501⟩,⟨(R Z1462 u124 124),Z6210,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2512 113),Z7345,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3876⟩,⟨⟨Z671,(R Z5517 u120 120),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6414,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2757 u38 38),(R Z7563 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z4836,Z139,Z139⟩,⟨(R u24 Z1108 24),(R Z5748 u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z2071 102),Z6735,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3207⟩,⟨⟨(R Z351 u103 103),Z5096,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1353,(R (R Z6044 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z7030 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩,⟨⟨Z539,Z5418,Z539,Z539⟩,⟨(R u93 Z1497 93),Z6278,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4042⟩,⟨⟨(R Z772 u80 80),(R Z5564 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1789,Z6498,Z1789,Z1789⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7696 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z923 84),(R Z5627 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1833 44),Z6558,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2965,Z7744,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4897 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R Z5830 u103 103),Z1193,Z1193⟩,⟨Z2187,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2187,Z2187⟩,Z3352⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5149 u100 100) u103 103),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1401,Z6106,Z1401,Z1401⟩,⟨(R u45 Z2383 45),Z7139,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3689⟩,⟨⟨Z563,(R Z5456 u103 103),Z563,Z563⟩,⟨(R u93 Z1534 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2589 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1963 102),(R Z6598 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7786 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4990 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1221 24),Z5958,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2240 u108 108),Z6850,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3456⟩,⟨⟨Z476,Z5216,Z476,Z476⟩,⟨(R u60 Z1429 60),Z6156,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7206,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3818⟩,⟨⟨(R Z612 u80 80),(R (R Z5493 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1606,Z6380,Z1606,Z1606⟩,⟨(R Z2651 u20 20),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4809 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R Z5725 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,Z6668,Z2030,Z2030⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7839 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z323,(R Z5047 u120 120),Z323,Z323⟩,⟨Z1322,Z6014,Z1322,Z1322⟩,⟨(R u45 Z2297 45),Z6879,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3506⟩,⟨⟨Z507,(R (R (R Z5276 u63 63) u100 100) u127 127),Z507,Z507⟩,⟨(R u93 Z1485 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3881⟩,⟨⟨(R Z718 u80 80),(R Z5532 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6426,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2777 102),Z7589,(R u102 Z2777 102),(R u102 Z2777 102)⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4854,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1139,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1139,Z1139⟩,⟨(R u109 Z2121 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u24 Z356 24),Z5108,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1357,Z6062,Z1357,Z1357⟩,⟨(R u45 Z2330 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩,⟨⟨Z544,Z5424,Z544,Z544⟩,⟨(R u29 Z1501 29),Z6288,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4050⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5571 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1815 u100 100),Z6512,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u24 Z2847 24),Z7707,(R u24 Z2847 24),(R u24 Z2847 24)⟩,Z4470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24362 ok24362)
