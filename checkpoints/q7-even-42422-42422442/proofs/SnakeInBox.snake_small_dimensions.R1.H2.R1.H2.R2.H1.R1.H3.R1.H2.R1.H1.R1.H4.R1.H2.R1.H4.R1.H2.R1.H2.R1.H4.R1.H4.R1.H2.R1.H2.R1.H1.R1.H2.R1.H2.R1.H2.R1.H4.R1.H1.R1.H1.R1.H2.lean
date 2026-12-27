import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s20153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967723868206) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 9076626843361478115376) (lf 12282388627) (lf 12282388627)) (lf 778333) (lf 3440943)) (node (node (lf 112711552835723) (lf 6715425586424339398702) (lf 112711552835723) (lf 112711552835723)) (node (lf 417835) (lf 9076734941847163109446) (lf 417835) (lf 417835)) (lf 16443580645) (lf 3375473)) (node (node (lf 1253401) (lf 9298113886230101524552) (lf 1253401) (lf 1253401)) (lf 56630687948871) (lf 7449960495) (lf 15033720928)) (node (node (lf 1044936280432214152) (lf 1153030365653811212) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 8707854109071898083468) (lf 7852597305) (lf 8265006115321614434320))) (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573461) (lf 127555160834096) (lf 134702322573461) (lf 134702322573461)) (lf 6510321749) (lf 3350935)) (node (node (lf 44531361882121) (lf 864786791201767470) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058221) (lf 8781713142954398154832) (lf 12685058221) (lf 12685058221)) (lf 15638257863) (lf 3539321)) (node (node (lf 319523) (lf 76974940848136) (lf 319523) (lf 319523)) (lf 57729796874309) (lf 7047094321) (lf 1135012670153392192)) (node (node (lf 59926403915789) (lf 8707655917696434176020) (lf 59926403915789) (lf 59926403915789)) (lf 53331750412305) (lf 141304224653533) (lf 10201186328))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416639155) (lf 108863999754296) (lf 12416639155) (lf 12416639155)) (lf 1843297) (lf 3457357)) (node (node (lf 12013707411) (lf 7896161322331974303790) (lf 12013707411) (lf 12013707411)) (lf 140750441906352) (lf 109412288176133265261412394) (lf 1134986279256350736)) (node (node (lf 99517413499013) (lf 9002893888271801679880) (lf 99517413499013) (lf 99517413499013)) (lf 1044949476249731208) (lf 8389566549) (lf 94567664025616)) (node (node (lf 11142328850567662002218) (lf 8707691955289546227748) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 123159329734800) (lf 141304157438144) (lf 6715425574329711493144))) (node (node (node (lf 10268844169) (lf 16912449614) (lf 10268844169) (lf 10268844169)) (node (lf 3825639449) (lf 8781587035567761784900) (lf 3825639449) (lf 3825639449)) (lf 1892547) (lf 3359067)) (node (node (lf 117108257235077) (lf 7896161325630509187124) (lf 117108257235077) (lf 117108257235077)) (lf 112713432342661) (lf 7315497005) (lf 13087801408)) (node (node (lf 15637880999) (lf 1153055654153191432) (lf 15637880999) (lf 15637880999)) (lf 114912724082829) (lf 1135041811574325428) (lf 9297933711458680799248)) (node (node (lf 11215908654132681342992) (lf 7674674288259443916838) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 134705007206597) (lf 3244321) (lf 918817892102406168)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161863598126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 8707746005082144538672) (lf 1482805) (lf 1482805)) (lf 778323) (lf 3244337)) (node (node (lf 112711552835717) (lf 7822230230848925761582) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466539) (lf 130855172161606) (lf 1466539) (lf 1466539)) (lf 15906676933) (lf 3482023)) (node (node (lf 10268876937) (lf 1135030259721961550) (lf 10268876937) (lf 10268876937)) (lf 1035945575462789314) (lf 16040943791) (lf 16912449603)) (node (node (lf 7181033515) (lf 9002947933666353479692) (lf 7181033515) (lf 7181033515)) (lf 12322920488879407095882) (lf 206716105719864) (lf 918813494055895056))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 135251742343216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389369941) (lf 3473729)) (node (node (lf 5435957257) (lf 7527172397661583638574) (lf 5435957257) (lf 5435957257)) (node (lf 4362592311) (lf 130857453863016) (lf 4362592311) (lf 4362592311)) (lf 16040911015) (lf 3391869)) (node (node (lf 1368227) (lf 8707529810309797806088) (lf 1368227) (lf 1368227)) (lf 114912455614661) (lf 1657385142991847472) (lf 109964249645128)) (node (node (lf 130304007577765) (lf 8707691946493453205524) (lf 130304007577765) (lf 130304007577765)) (lf 44535388905489) (lf 1153060609204125884) (lf 138548666662936))) (node (node (node (lf 40133315338245) (lf 116561655005256) (lf 40133315338245) (lf 40133315338245)) (node (lf 16577388723) (lf 127555697705016) (lf 16577388723) (lf 16577388723)) (lf 15101296848) (lf 3440975)) (node (node (lf 1220629) (lf 9298122879135705120814) (lf 1220629) (lf 1220629)) (lf 614467) (lf 16040943819) (lf 13087473688)) (node (node (lf 56628540203047) (lf 8707800026287440527368) (lf 56628540203047) (lf 56628540203047)) (lf 13758980235) (lf 112434676543674628493180980) (lf 105562780467216)) (node (node (lf 16040452267) (lf 108862657576996) (lf 16040452267) (lf 16040452267)) (lf 14430150867) (lf 3350935) (lf 7822230218754297856024))) (node (node (node (lf 900803498022609028) (lf 123159664394326) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12953526455) (lf 127556503011396) (lf 12953526455) (lf 12953526455)) (lf 1925283) (lf 3440993)) (node (node (lf 954846693886673028) (lf 900819986267308086) (lf 954846693886673028) (lf 954846693886673028)) (lf 125908377247941) (lf 130307900154029) (lf 13690830915)) (node (node (lf 12416491657) (lf 6789194529629104635916) (lf 12416491657) (lf 12416491657)) (lf 130306155323589) (lf 7986798679) (lf 7379481334988652527632)) (node (node (lf 12953460911) (lf 8707800042780114944038) (lf 12953460911) (lf 12953460911)) (lf 1098999269653364884) (lf 3260709) (lf 8265105198911463276568)))) (node (node (node (node (lf 1597573) (lf 123156980039726) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 8707755012281399296048) (lf 64325255864341) (lf 64325255864341)) (lf 1007691) (lf 3408183)) (node (node (lf 918828891648401546) (lf 7379517380278345973806) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362575917) (lf 1153052359779008582) (lf 4362575917) (lf 4362575917)) (lf 15369543845) (lf 3277173)) (node (node (lf 221203) (lf 140749299908635) (lf 221203) (lf 221203)) (lf 126458200121538) (lf 7449976913) (lf 900827139401121836)) (node (node (lf 11745452171) (lf 134149814779916) (lf 11745452171) (lf 11745452171)) (lf 44535523156041) (lf 2072701) (lf 9298113855443775946768))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424645268) (lf 8781713125362212110384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980386013) (lf 3178821)) (node (node (lf 14026940557) (lf 918829986730311726) (lf 14026940557) (lf 14026940557)) (node (lf 4362575921) (lf 130857722298476) (lf 4362575921) (lf 4362575921)) (lf 1908841) (lf 3506557)) (node (node (lf 10773348927599370608674) (lf 7674638242969750470664) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 114912455614601) (lf 16443662547) (lf 83572547584016)) (node (node (lf 8707655931444491223180) (lf 127553281785876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510223433) (lf 17181884654) (lf 9297933715856727310360))) (node (node (node (lf 9740205143287027277830) (lf 13690847308) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737953558581) (lf 135252279214136) (lf 35737953558581) (lf 35737953558581)) (lf 106994141370981130044981282) (lf 3391829)) (node (node (lf 46732801122309) (lf 9297978767246163886132) (lf 46732801122309) (lf 46732801122309)) (lf 1663171) (lf 1941613) (lf 13087637548)) (node (node (lf 12282355879) (lf 1153035862943596552) (lf 12282355879) (lf 12282355879)) (lf 59928820162629) (lf 139104664461493) (lf 116557896908816)) (node (node (lf 35737416622125) (lf 129753378816036) (lf 35737416622125) (lf 35737416622125)) (lf 8929188018558074372242) (lf 3547567) (lf 819738700300075032))) (node (node (node (lf 1400971) (lf 7527055302971760164908) (lf 1400971) (lf 1400971)) (node (lf 12416622745) (lf 135253084520516) (lf 12416622745) (lf 12416622745)) (lf 8929278100447367282850) (lf 3162467)) (node (node (lf 1253523) (lf 918839882334961728) (lf 1253523) (lf 1253523)) (lf 7822338331541218279556) (lf 139104127393965) (lf 1597518)) (node (node (lf 15637881009) (lf 1153018271025725452) (lf 15637881009) (lf 15637881009)) (lf 130306960629957) (lf 16577880247) (lf 7822230214356251344912)) (node (node (lf 12953460881) (lf 1153035864956862502) (lf 12953460881) (lf 12953460881)) (lf 1761367) (lf 3211559) (lf 105564659515436)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (node (lf 101716973740197) (lf 8707800048277673082928) (lf 101716973740197) (lf 101716973740197)) (lf 1810635) (lf 3522871)) (node (node (lf 1433739) (lf 8264961095818015064110) (lf 1433739) (lf 1433739)) (node (lf 8389107757) (lf 134154378182736) (lf 8389107757) (lf 8389107757)) (lf 7986798631) (lf 3424633)) (node (node (lf 6510092313) (lf 13959651408) (lf 6510092313) (lf 6510092313)) (lf 40136939708425) (lf 7449747505) (lf 900827139535339566)) (node (node (lf 1417261) (lf 1153055654421626892) (lf 1417261) (lf 1417261)) (lf 53331750412361) (lf 14020088513050138345532) (lf 100065759117336))) (node (node (node (lf 13221601413) (lf 112163071557696) (lf 13221601413) (lf 13221601413)) (node (lf 11437260579666835947558) (lf 7674728341350577111096) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1135030266232471756) (lf 3162439)) (node (node (lf 114908697043081) (lf 954858784151945262) (lf 114908697043081) (lf 114908697043081)) (node (lf 141300197728433) (lf 8781713156148537688168) (lf 141300197728433) (lf 141300197728433)) (lf 15638257865) (lf 10939924496)) (node (node (lf 12148121765) (lf 7674674271766769500168) (lf 12148121765) (lf 12148121765)) (lf 936859236700815496) (lf 16309182643) (lf 7084234350616960499728)) (node (node (lf 1433647) (lf 17181081620) (lf 1433647) (lf 1433647)) (lf 114912724066449) (lf 17249050849) (lf 7527055291976643887128))) (node (node (node (lf 110510650499205) (lf 138552156323916) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362543159) (lf 108864805060676) (lf 4362543159) (lf 4362543159)) (lf 1876163) (lf 3424599)) (node (node (lf 99516071190675) (lf 7822320306140008218676) (lf 99516071190675) (lf 99516071190675)) (lf 55531042086981) (lf 7315693645) (lf 12215148598)) (node (node (lf 12416589991) (lf 134149546344456) (lf 12416589991) (lf 12416589991)) (lf 100344827939109294114947140) (lf 1135041812513980596) (lf 6420241635954756255760)) (node (node (lf 3288719377) (lf 7231916401692590342182) (lf 3288719377) (lf 3288719377)) (lf 12544308438262509879316) (lf 3293449) (lf 864774696573861912))) (node (node (node (lf 42334217707533) (lf 9297969755648862617644) (lf 42334217707533) (lf 42334217707533)) (node (lf 499763) (lf 8560226107782356140102) (lf 499763) (lf 499763)) (lf 7852564549) (lf 3359083)) (node (node (lf 1499283) (lf 918844280381472840) (lf 1499283) (lf 1499283)) (lf 1630279) (lf 1135037413930401964) (lf 14362632278)) (node (node (lf 1044936280432230564) (lf 8707691942095406694412) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 8117504253868195217548) (lf 1112522164304265398) (lf 819734302253563920)) (node (node (lf 7717969971) (lf 101166881374256) (lf 7717969971) (lf 7717969971)) (lf 1540295950055694406) (lf 3391789) (lf 116559775957036))))) (node (node (node (node (node (lf 155653) (lf 100067235512366) (lf 155653) (lf 155653)) (node (lf 16308953267) (lf 1153022671488221232) (lf 16308953267) (lf 16308953267)) (lf 761939) (lf 3457327)) (node (node (lf 95117487743109) (lf 7084360467899201519662) (lf 95117487743109) (lf 95117487743109)) (node (lf 94905178124558540946620442) (lf 1153035867104346182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15638241477) (lf 3408241)) (node (node (lf 1677893641) (lf 1008918473160114252) (lf 1677893641) (lf 1677893641)) (lf 47834057990151) (lf 7449927759) (lf 15033172035)) (node (node (lf 1400875) (lf 114358605185036) (lf 1400875) (lf 1400875)) (lf 100949364644900102929465414) (lf 206716105818216) (lf 900799095546380304))) (node (node (node (lf 1409392645) (lf 123157382692916) (lf 1409392645) (lf 1409392645)) (node (lf 103916265447573) (lf 129754184122416) (lf 103916265447573) (lf 103916265447573)) (lf 6510321741) (lf 3375425)) (node (node (lf 3288473613) (lf 7822284274044454305838) (lf 3288473613) (lf 3288473613)) (node (lf 16980091061) (lf 9003074071839315427408) (lf 16980091061) (lf 16980091061)) (lf 15638257831) (lf 3187075)) (node (node (lf 352291) (lf 8707493781512778776584) (lf 352291) (lf 352291)) (lf 44535120437257) (lf 1657385143260479568) (lf 918844280247222339)) (node (node (lf 90673421238059478307651620) (lf 9002803822876323872788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436465169) (lf 141304224653501) (lf 116558433779736))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (node (lf 12416639143) (lf 114361557975096) (lf 12416639143) (lf 12416639143)) (lf 6510321745) (lf 3490125)) (node (node (lf 1466515) (lf 8265096203806836424750) (lf 1466515) (lf 1466515)) (lf 140750441873584) (lf 16040960235) (lf 10200834072)) (node (node (lf 8412526040113556504708) (lf 108860778528776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5302231115) (lf 8389566517) (lf 95667175669776)) (node (node (lf 11142328850567662002214) (lf 7305793448880598712356) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 123159329702032) (lf 3162371) (lf 7084360455804573614104))) (node (node (node (lf 110511187435657) (lf 117661971955796) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362543129) (lf 9002947964452679057476) (lf 4362543129) (lf 4362543129)) (lf 1892515) (lf 3318163)) (node (node (lf 117110136316053) (lf 8265096207105371308084) (lf 117110136316053) (lf 117110136316053)) (lf 125908377215173) (lf 68726792233005) (lf 13423108168)) (node (node (lf 15637733513) (lf 7674512144379207122956) (lf 15637733513) (lf 15637733513)) (lf 130305886871749) (lf 2023543) (lf 6641611572038928285712)) (node (node (lf 11879702701) (lf 107763280150566) (lf 11879702701) (lf 11879702701)) (lf 121510330671253) (lf 3178789) (lf 9298077831044803428376)))) (node (node (node (node (lf 1138821) (lf 11677581358) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 1153029268558086192) (lf 64324987412517) (lf 64324987412517)) (lf 778315) (lf 3391797)) (node (node (lf 774698310208405636) (lf 7896017207143898185774) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12617924778) (lf 134153707094086) (lf 12617924778) (lf 12617924778)) (lf 15906676901) (lf 3506545)) (node (node (lf 12416393365) (lf 9298167936022699835476) (lf 12416393365) (lf 12416393365)) (lf 117661167575234) (lf 16040911023) (lf 16913031292)) (node (node (lf 11745468587) (lf 1153035863212032012) (lf 11745468587) (lf 11745468587)) (lf 12322920488879407095878) (lf 206715971502136) (lf 9298077826646756917264))) (node (node (node (lf 4630683653) (lf 112162400469046) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 17181311024) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8389369933) (lf 3506497)) (node (node (lf 5436219409) (lf 7896107279136445759534) (lf 5436219409) (lf 5436219409)) (node (lf 4362592303) (lf 134155988795496) (lf 4362592303) (lf 4362592303)) (lf 16577781959) (lf 3416479)) (node (node (lf 1400995) (lf 90169080578056) (lf 1400995) (lf 1400995)) (lf 128106595147973) (lf 1657384043480219696) (lf 954873085252239432)) (node (node (lf 103915460010125) (lf 9002839851673342902292) (lf 103915460010125) (lf 103915460010125)) (lf 6510223437) (lf 1153060608667254972) (lf 7084324427007554584600))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (node (lf 16577388711) (lf 129754720993336) (lf 16577388711) (lf 16577388711)) (lf 17181712604) (lf 3457359)) (node (node (lf 46732801122323) (lf 7084369478396991160372) (lf 46732801122323) (lf 46732801122323)) (lf 680003) (lf 16040943787) (lf 810737553325326360)) (node (node (lf 10846928735012479320070) (lf 8781587002582412951560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15772246155) (lf 139104664576213) (lf 109960827043856)) (node (node (lf 16040452263) (lf 8560181053094384680996) (lf 16040452263) (lf 16040452263)) (lf 16309199059) (lf 3416479) (lf 8264952076524132401176))) (node (node (node (lf 1138699) (lf 138552827412566) (lf 1138699) (lf 1138699)) (node (lf 12416639129) (lf 129755526299716) (lf 12416639129) (lf 12416639129)) (lf 1990851) (lf 3473761)) (node (node (lf 954862087250813074) (lf 7896107283534492270646) (lf 954862087250813074) (lf 954862087250813074)) (lf 117111747289221) (lf 139104127590605) (lf 13691805772)) (node (node (lf 15637880997) (lf 7674638245168773726220) (lf 15637880997) (lf 15637880997)) (lf 114912724033677) (lf 7986798647) (lf 7527055287578597376016)) (node (node (lf 12953460909) (lf 8781587019075087368230) (lf 12953460909) (lf 12953460909)) (lf 1098995421161226388) (lf 3309861) (lf 95669054717996)))) (node (node (node (node (lf 1204363) (lf 138550143057966) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 1153030368069730352) (lf 64324987297813) (lf 64324987297813)) (lf 614427) (lf 3424567)) (node (node (lf 918828891648401540) (lf 7527091332868290822190) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8389140541) (lf 127557308317776) (lf 8389140541) (lf 8389140541)) (lf 7047274535) (lf 3252619)) (node (node (lf 221195) (lf 13288128539) (lf 221195) (lf 221195)) (lf 1646665) (lf 7449976881) (lf 918841537910636588)) (node (node (lf 15772016811) (lf 135249326424076) (lf 15772016811) (lf 15772016811)) (lf 53331750412365) (lf 14020088513050675347548) (lf 94568200896536))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 9003074054247129382960) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3195205)) (node (node (lf 11879456905) (lf 7822338317239982850094) (lf 11879456905) (lf 11879456905)) (node (lf 4362543153) (lf 135255768875116) (lf 4362543153) (lf 4362543153)) (lf 860263) (lf 3539325)) (node (node (lf 10773348923200854310916) (lf 96766150443016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107132035269) (lf 16443662515) (lf 6346364587667236257808)) (node (node (lf 8707709976289488486540) (lf 129752305074196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5436416017) (lf 2097398) (lf 6715398552731947221016))) (node (node (node (lf 9740205143287027277828) (lf 116561923440716) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339772813337) (lf 17181376568) (lf 31339772813337) (lf 31339772813337)) (lf 1892581) (lf 3424597)) (node (node (lf 10182836929063844724740) (lf 7822284277342989189172) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1728707) (lf 7315742797) (lf 11678277678)) (node (node (lf 15503581351) (lf 127552476479496) (lf 15503581351) (lf 15503581351)) (lf 44535388872717) (lf 139104664330421) (lf 117657408552976)) (node (node (lf 26941189365777) (lf 17181212708) (lf 26941189365777) (lf 26941189365777)) (lf 1744981) (lf 3383707) (lf 8264961083723387158552))) (node (node (node (lf 1663115) (lf 8264925065921484406828) (lf 1663115) (lf 1663115)) (node (lf 12953526425) (lf 17181474884) (lf 12953526425) (lf 12953526425)) (lf 1876069) (lf 3195235)) (node (node (lf 12282175635) (lf 8265096213702441074752) (lf 12282175635) (lf 12282175635)) (lf 8412634141899923931268) (lf 1135037413930598604) (lf 14228414548)) (node (node (lf 15637815433) (lf 7231952416195958210572) (lf 15637815433) (lf 15637815433)) (lf 130305886822541) (lf 16577781975) (lf 9297969740255699828752)) (node (node (lf 864788446912544912) (lf 127554489745446) (lf 864788446912544912) (lf 864788446912544912)) (lf 1540282755446358086) (lf 3260711) (lf 109962706092076)))) (node (node (node (node (lf 1597587) (lf 112162266251316) (lf 1597587) (lf 1597587)) (node (lf 101716973740181) (lf 8781587024572645507120) (lf 101716973740181) (lf 101716973740181)) (lf 1728715) (lf 3359035)) (node (node (lf 11678122122) (lf 9297978763947629002798) (lf 11678122122) (lf 11678122122)) (node (lf 12953559221) (lf 135253889826896) (lf 12953559221) (lf 12953559221)) (lf 6912794663) (lf 3449251)) (node (node (lf 6510092305) (lf 1062963868517138459) (lf 6510092305) (lf 6510092305)) (lf 57729796874311) (lf 7315726417) (lf 918839888039215168)) (node (node (lf 26941055082509) (lf 6494001592850987663380) (lf 26941055082509) (lf 26941055082509)) (lf 5436465225) (lf 114852565098911132447113276) (lf 105563317338136))) (node (node (node (lf 11074183301) (lf 12885540928) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544570728498) (lf 107764488110136) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 6510338135) (lf 3293511)) (node (node (lf 114910844559497) (lf 963865983540903982) (lf 114910844559497) (lf 114910844559497)) (node (lf 141300197695665) (lf 9003074085033454960744) (lf 141300197695665) (lf 141300197695665)) (lf 15638241481) (lf 9664225296)) (node (node (lf 11611185285) (lf 101164197019656) (lf 11611185285) (lf 11611185285)) (lf 8560226109437932765320) (lf 1108019665060905138) (lf 7526956208386795044880)) (node (node (lf 61026184060967) (lf 9003056024455457079316) (lf 61026184060967) (lf 61026184060967)) (lf 123709085556881) (lf 17249050817) (lf 783709903281045528))) (node (node (node (lf 10268778629) (lf 14227767374) (lf 10268778629) (lf 10268778629)) (node (lf 3825655833) (lf 9002902928456405270596) (lf 3825655833) (lf 3825655833)) (lf 1876131) (lf 3473751)) (node (node (lf 117108257235091) (lf 9298059832039456702516) (lf 117108257235091) (lf 117108257235091)) (lf 97926681115941660810297348) (lf 7315693613) (lf 13087719478)) (node (node (lf 11879637129) (lf 135249057988616) (lf 11879637129) (lf 11879637129)) (lf 100344827939109294114947084) (lf 1135041812513849524) (lf 7084324422609508073488)) (node (node (lf 4362477613) (lf 96768163708966) (lf 4362477613) (lf 4362477613)) (lf 134704470319301) (lf 3244301) (lf 8265006119719660945432))) (node (node (node (lf 9887797121270128132100) (lf 7527136367765052981292) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 499755) (lf 8707800060372300988486) (lf 499755) (lf 499755)) (lf 7852564517) (lf 3391851)) (node (node (lf 1761427) (lf 954873077803106376) (lf 1761427) (lf 1761427)) (lf 47834058006599) (lf 1135037413527748780) (lf 14362001475)) (node (node (lf 1044931881714614408) (lf 107761535320076) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 8707800064226900869260) (lf 7986913385) (lf 9297978747454954586128)) (node (node (lf 12282405043) (lf 8707691961886615994416) (lf 12282405043) (lf 12282405043)) (lf 16577650899) (lf 3457325) (lf 117659287601196))))) (node (node (node (node (node (lf 155655) (lf 105564793733166) (lf 155655) (lf 155655)) (node (lf 16308920467) (lf 7674728336952530599984) (lf 16308920467) (lf 16308920467)) (lf 761931) (lf 3506479)) (node (node (lf 112709673787525) (lf 7379508373079091216430) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548467) (lf 127556637229126) (lf 1548467) (lf 1548467)) (lf 15638241445) (lf 3441009)) (node (node (lf 3825410069) (lf 1135019264605536332) (lf 3825410069) (lf 3825410069)) (lf 98531217785703672605851654) (lf 7449927727) (lf 15033983072)) (node (node (lf 3154485291) (lf 8707800028486463782924) (lf 3154485291) (lf 3154485291)) (lf 12322848423588720623686) (lf 1693418338862825528) (lf 7896107262643771342864))) (node (node (node (lf 2483134469) (lf 138550545711156) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460757) (lf 130853695766576) (lf 134702859460757) (lf 134702859460757)) (lf 8389402717) (lf 3408193)) (node (node (lf 5435957261) (lf 7896071250339426730030) (lf 5435957261) (lf 5435957261)) (node (lf 16980091053) (lf 1153055658985029712) (lf 16980091053) (lf 16980091053)) (lf 16577847527) (lf 3219847)) (node (node (lf 417827) (lf 1152998479547695112) (lf 417827) (lf 417827)) (lf 57729259970569) (lf 1657385143260479536) (lf 918844288233209928)) (node (node (lf 90673421238059478307651596) (lf 1153018271562596372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53331750395977) (lf 1153060609204256988) (lf 117657945423896))) (node (node (node (lf 4764803079) (lf 112163608428616) (lf 4764803079) (lf 4764803079)) (node (lf 16577405111) (lf 8707800052675719594040) (lf 16577405111) (lf 16577405111)) (lf 1585320401457348688) (lf 3359055)) (node (node (lf 1728659) (lf 9298113871936450363438) (lf 1728659) (lf 1728659)) (lf 565315) (lf 15906726091) (lf 10939990040)) (node (node (lf 1368103) (lf 9002902895471056437256) (lf 1368103) (lf 1368103)) (lf 7181279307) (lf 7852433461) (lf 98965710602256)) (node (node (lf 11879702699) (lf 107763145932836) (lf 11879702699) (lf 11879702699)) (lf 1728595) (lf 3187075) (lf 7527082313574408159256))) (node (node (node (lf 13490069641) (lf 123159530176596) (lf 13490069641) (lf 13490069641)) (node (lf 106115288719541) (lf 9076734940747651481668) (lf 106115288719541) (lf 106115288719541)) (lf 1990891) (lf 3375457)) (node (node (lf 117110136283269) (lf 9298167918430513791028) (lf 117110136283269) (lf 117110136283269)) (lf 117111478853765) (lf 139104127639757) (lf 13423370312)) (node (node (lf 12416589989) (lf 9002677717688710758412) (lf 12416589989) (lf 12416589989)) (lf 112713566560397) (lf 7986896983) (lf 6715398548333900709904)) (node (node (lf 106114751783085) (lf 108862791794726) (lf 106114751783085) (lf 106114751783085)) (lf 1098999269653364932) (lf 3195173) (lf 963853888912998424)))) (node (node (node (node (lf 1204357) (lf 116559910174766) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 7674737344151785357360) (lf 31339638464533) (lf 31339638464533)) (lf 778267) (lf 3424565)) (node (node (lf 918813498284261508) (lf 8264952088618760306734) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1548349) (lf 135253218738246) (lf 1548349) (lf 1548349)) (lf 16443547845) (lf 3178869)) (node (node (lf 12416393353) (lf 828759092217905179) (lf 12416393353) (lf 12416393353)) (lf 126457260597442) (lf 131407344877742) (lf 810742501865848876)) (node (node (lf 11611234443) (lf 127552744914956) (lf 11611234443) (lf 11611234443)) (lf 12322920488879339946054) (lf 1024123) (lf 954842291477528592))) (node (node (node (lf 4630814725) (lf 12214452278) (lf 4630814725) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 8707908134668730171440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101305045) (lf 3522881)) (node (node (lf 9731940489) (lf 8265042160611307880494) (lf 9731940489) (lf 9731940489)) (node (lf 4228309039) (lf 135255500439656) (lf 4228309039) (lf 4228309039)) (lf 16577781927) (lf 3441021)) (node (node (lf 1466531) (lf 91268592222216) (lf 1466531) (lf 1466531)) (lf 110514274869385) (lf 1990771) (lf 1135017070347386952)) (node (node (lf 6936768500368374268044) (lf 107762072190996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 53331750395921) (lf 1139544861982818492) (lf 7527046284777389129752))) (node (node (node (lf 9739988966106397196292) (lf 123158724870216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1107986675685277862) (lf 130854232637496) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 140752589652176) (lf 3490127)) (node (node (lf 29138736029701) (lf 7527091336166825705524) (lf 29138736029701) (lf 29138736029701)) (lf 1614019) (lf 15772246187) (lf 11544059948)) (node (node (lf 10847144907794593103878) (lf 9002947931467330224136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1053954476615417994) (lf 139104664576181) (lf 112159850332176)) (node (node (lf 1071953480082866342) (lf 114360215797796) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 14295916691) (lf 3449251) (lf 9297969744653746339864))) (node (node (node (lf 1155211) (lf 138553498501216) (lf 1155211) (lf 1155211)) (node (lf 12953526453) (lf 130855037943876) (lf 12953526453) (lf 12953526453)) (lf 1990819) (lf 3490145)) (node (node (lf 954862087049461892) (lf 9298059833138968330294) (lf 954862087049461892) (lf 954862087049461892)) (lf 125908377182341) (lf 139104127590573) (lf 1335374)) (node (node (lf 15637717129) (lf 96766418878476) (lf 15637717129) (lf 15637717129)) (lf 130306960662733) (lf 7986667575) (lf 9297942718657935556624)) (node (node (lf 11879686289) (lf 9002947947960004640806) (lf 11879686289) (lf 11879686289)) (lf 9003002017000365523092) (lf 3326245) (lf 98967589650476)))) (node (node (node (node (lf 1335435) (lf 100067638165556) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337380) (lf 114361021104176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 104576584825608356753915930) (lf 3473719)) (node (node (lf 1187979) (lf 819750794927980590) (lf 1187979) (lf 1187979)) (node (lf 4094074925) (lf 129756331606096) (lf 4094074925) (lf 4094074925)) (lf 7449927751) (lf 3375481)) (node (node (lf 4362280977) (lf 13288562758) (lf 4362280977) (lf 4362280977)) (lf 44535120453701) (lf 7449944145) (lf 1135001675037114412)) (node (node (lf 15771984011) (lf 9003074034455920082956) (lf 15771984011) (lf 15771984011)) (lf 5436465229) (lf 14020088513050675347516) (lf 95667712540696))) (node (node (node (lf 10000375941) (lf 138550679928886) (lf 10000375941) (lf 10000375941)) (node (lf 31339772796967) (lf 1153051258790969392) (lf 31339772796967) (lf 31339772796967)) (lf 16980353237) (lf 3293509)) (node (node (lf 14026940553) (lf 7896125293534955274286) (lf 14026940553) (lf 14026940553)) (node (lf 11806208975238779568176) (lf 17181802604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 860261) (lf 3383707)) (node (node (lf 10773348927598900822020) (lf 8707655911099364409352) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 128107132035209) (lf 16577880275) (lf 6420151563962208682000)) (node (node (lf 8707709974640019669132) (lf 130851816718356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510223377) (lf 2097390) (lf 7084333434206809341976))) (node (node (node (lf 84122371432581) (lf 117661435084876) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825655861) (lf 9003074058645175894072) (lf 3825655861) (lf 3825655861)) (lf 1925349) (lf 3359063)) (node (node (lf 10182981059645284720658) (lf 8265006135112823734324) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1613893) (lf 7315742765) (lf 12080930868)) (node (node (lf 15503646887) (lf 129751499767816) (lf 15503646887) (lf 15503646887)) (lf 59928820162573) (lf 134705544077493) (lf 123154966773776)) (node (node (lf 3288719405) (lf 9003074047650059616292) (lf 3288719405) (lf 3288719405)) (lf 64327135043605) (lf 3211529) (lf 7379562404179991855128))) (node (node (node (lf 13624500363) (lf 7527082324569524437036) (lf 13624500363) (lf 13624500363)) (node (lf 864792845495992472) (lf 1153052359644790852) (lf 864792845495992472) (lf 864792845495992472)) (lf 7047258149) (lf 3309923)) (node (node (lf 1499289) (lf 9298113881832055013440) (lf 1499289) (lf 1499289)) (lf 8412670170696942895236) (lf 1135037413930598572) (lf 14227767363)) (node (node (lf 15637880969) (lf 7674674273965792755724) (lf 15637880969) (lf 15637880969)) (lf 130306960629901) (lf 16577781943) (lf 7084369458605781860368)) (node (node (lf 1466419) (lf 129753513033766) (lf 1466419) (lf 1466419)) (lf 1540295950055694418) (lf 3309863) (lf 112161729380396)))) (node (node (node (node (lf 873787397950750852) (lf 12080234548) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 99517816152213) (lf 9002947953457562779696) (lf 99517816152213) (lf 99517816152213)) (lf 14765670602) (lf 3391803)) (node (node (lf 1187857) (lf 7379562416274619760686) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 8707908152260916215888) (lf 12953559213) (lf 12953559213)) (lf 16040927463) (lf 3473785)) (node (node (lf 158336117047312) (lf 6493884492663606050824) (lf 158336117047312) (lf 158336117047312)) (lf 44535120453641) (lf 7315726385) (lf 105564055650368)) (node (node (lf 59926672416805) (lf 6789194534027151147028) (lf 59926672416805) (lf 59926672416805)) (lf 44535523123217) (lf 141304224719085) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (node (lf 11437512781245968695334) (lf 8707746009480191049784) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 6510338127) (lf 3391821)) (node (node (lf 936845489248239752) (lf 1008901980485697582) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115490054320) (lf 1153055660864077932) (lf 106115490054320) (lf 106115490054320)) (lf 128108541542600) (lf 13087408144)) (node (node (lf 15369347237) (lf 7674728314962298044424) (lf 15369347237) (lf 15369347237)) (lf 1044945627757707400) (lf 2007157) (lf 684626313432203280)) (node (node (lf 11142112670088899674150) (lf 1153055654958497812) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 123709085524113) (lf 17248821441) (lf 8264925054926368129048))) (node (node (node (lf 110511187370117) (lf 14362001486) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737953542169) (lf 114362363281476) (lf 35737953542169) (lf 35737953542169)) (lf 1925351) (lf 3490135)) (node (node (lf 117110136283283) (lf 9298077846437966217268) (lf 117110136283283) (lf 117110136283283)) (lf 97926681115943859833552900) (lf 8389501005) (lf 12886237248)) (node (node (lf 15637815463) (lf 17180983304) (lf 15637815463) (lf 15637815463)) (lf 114912724082885) (lf 1103514964915290292) (lf 7527046280379342618640)) (node (node (lf 3288702993) (lf 9002803832771928522790) (lf 3288702993) (lf 3288702993)) (lf 117112149942421) (lf 3260685) (lf 9298023787849274884120))) (node (node (node (lf 95117487743115) (lf 8265006130714777223212) (lf 95117487743115) (lf 95117487743115)) (node (lf 516147) (lf 8781587036667273412678) (lf 516147) (lf 516147)) (lf 6778560549) (lf 3457387)) (node (node (lf 1761463) (lf 963880277192065096) (lf 1761463) (lf 1761463)) (lf 56630687899719) (lf 1957999) (lf 14362894422)) (node (node (lf 1044936279761125512) (lf 1153029266142167052) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8707854109071898132620) (lf 7986913337) (lf 864770298527350800)) (node (node (lf 12148170899) (lf 8781478938181588418608) (lf 12148170899) (lf 12148170899)) (lf 16577650887) (lf 3359023) (lf 123156845821996))))) (node (node (node (node (node (lf 155659) (lf 109962840309806) (lf 155659) (lf 155659)) (node (lf 8929043885775664726162) (lf 107763951239216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 761883) (lf 3522863)) (node (node (lf 112711552868493) (lf 810743595673223214) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548459) (lf 129755660517446) (lf 1548459) (lf 1548459)) (lf 16443613413) (lf 3457393)) (node (node (lf 3825410057) (lf 1008923970718318670) (lf 3825410057) (lf 3825410057)) (lf 127008023060679) (lf 7449731119) (lf 16912769148)) (node (node (lf 3154468875) (lf 8781587004781436207116) (lf 3154468875) (lf 3154468875)) (lf 12322920481182758551622) (lf 206716105818168) (lf 9298059812248247402512))) (node (node (node (lf 4630618117) (lf 105565330604086) (lf 4630618117) (lf 4630618117)) (node (lf 6936804533563976614036) (lf 134152230699056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6241820749) (lf 3440961)) (node (node (lf 3288473609) (lf 8265006131814288850990) (lf 3288473609) (lf 3288473609)) (node (lf 1135012671898681516) (lf 129757942218856) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16040911047) (lf 3375485)) (node (node (lf 1351843) (lf 81372987424776) (lf 1351843) (lf 1351843)) (lf 57729796874249) (lf 1657385143260282928) (lf 109956397858883)) (node (node (lf 130304007577771) (lf 101165002326036) (lf 130304007577771) (lf 130304007577771)) (lf 5436448841) (lf 1153060609204256956) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 13422411848) (lf 4765048839) (lf 4765048839)) (node (lf 12282388647) (lf 1153035866164822072) (lf 12282388647) (lf 12282388647)) (lf 141302345474257) (lf 3408207)) (node (node (lf 14161436819) (lf 8265105211006091182126) (lf 14161436819) (lf 14161436819)) (lf 581699) (lf 15906726059) (lf 10201096216)) (node (node (lf 30239724199943) (lf 114358336749576) (lf 30239724199943) (lf 30239724199943)) (lf 15772262603) (lf 68727329169461) (lf 100065222246416)) (node (node (lf 16040468655) (lf 8560172045895129923620) (lf 16040468655) (lf 16040468655)) (lf 5839167571) (lf 3293443) (lf 810731501045317656))) (node (node (node (lf 13490135177) (lf 138552693194836) (lf 13490135177) (lf 13490135177)) (node (lf 12416639157) (lf 1153035866970128452) (lf 12416639157) (lf 12416639157)) (lf 1925315) (lf 3408225)) (node (node (lf 810731505810817156) (lf 8265006136212335362102) (lf 810731505810817156) (lf 810731505810817156)) (lf 125907571875973) (lf 139104127639725) (lf 13691543628)) (node (node (lf 11879620745) (lf 90169349013516) (lf 11879620745) (lf 11879620745)) (lf 130305886871693) (lf 7986896951) (lf 7084333429808762830864)) (node (node (lf 97318524526737) (lf 114360350015526) (lf 97318524526737) (lf 97318524526737)) (lf 990909030104334484) (lf 3227941) (lf 1008889885857792024)))) (node (node (node (node (lf 1335429) (lf 117659421818926) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 108863462883376) (lf 64325255864357) (lf 64325255864357)) (lf 680011) (lf 3359031)) (node (node (lf 7527046280383705464964) (lf 9297969756748374245422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362575925) (lf 17181491270) (lf 4362575925) (lf 4362575925)) (lf 16443547813) (lf 3195253)) (node (node (lf 101165338624136) (lf 828759096714264624) (lf 101165338624136) (lf 101165338624136)) (lf 1035945575462789314) (lf 7449976937) (lf 864785697394393132)) (node (node (lf 15772000427) (lf 129751768203276) (lf 15772000427) (lf 15772000427)) (lf 1712209) (lf 1007723) (lf 1134986279256702992))) (node (node (node (lf 9463472261) (lf 116560447045686) (lf 9463472261) (lf 9463472261)) (node (lf 9002857884217955877012) (lf 8781695110963702595632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101305037) (lf 3547567)) (node (node (lf 11879456909) (lf 9298059828740921819182) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 17181769832) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 3473789)) (node (node (lf 1351717) (lf 6789194527430081380360) (lf 1351717) (lf 1351717)) (lf 128107132035271) (lf 16577896691) (lf 112163272900684)) (node (node (lf 8707709976289488486564) (lf 108861583835156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448785) (lf 17249001711) (lf 8264916047727113371672))) (node (node (node (lf 9740205138888510980100) (lf 138551887888456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515577) (lf 134152767569976) (lf 1515577) (lf 1515577)) (lf 17181712592) (lf 3539279)) (node (node (lf 46732801155093) (lf 8264961099116549947444) (lf 46732801155093) (lf 46732801155093)) (lf 1630403) (lf 1071986469458493610) (lf 11543273516)) (node (node (lf 10847144912192639614982) (lf 9076734907762302648328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1679437) (lf 139104664461525) (lf 9664315408)) (node (node (lf 1450033) (lf 127554355527716) (lf 1450033) (lf 1450033)) (lf 16309215443) (lf 3482023) (lf 7084369463003828371480))) (node (node (node (lf 13624254603) (lf 7084333445201925619756) (lf 13624254603) (lf 13624254603)) (node (lf 106115288703129) (lf 134153572876356) (lf 106115288703129) (lf 106115288703129)) (lf 1597603) (lf 3514795)) (node (node (lf 954862087250813060) (lf 1008906378532208694) (lf 954862087250813060) (lf 954862087250813060)) (lf 8412670172896167502018) (lf 130307497500845) (lf 639043)) (node (node (lf 12416589961) (lf 8707655913298387664908) (lf 12416589961) (lf 12416589961)) (lf 130306155323533) (lf 16577880279) (lf 810727102998806544)) (node (node (lf 106114751766673) (lf 9076734924254977064998) (lf 106114751766673) (lf 106114751766673)) (lf 1098999269653250196) (lf 3162407) (lf 100067101294636)))) (node (node (node (node (lf 1597579) (lf 105565196386356) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593337364) (lf 8560226095687728234544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810643) (lf 3506487)) (node (node (lf 1433745) (lf 7896026214343152943150) (lf 1433745) (lf 1433745)) (node (lf 8389107765) (lf 130855843250256) (lf 8389107765) (lf 8389107765)) (lf 7449927719) (lf 3408249)) (node (node (lf 6509764625) (lf 13959299099) (lf 6509764625) (lf 6509764625)) (lf 57729259987013) (lf 7449944113) (lf 864786796906020910)) (node (node (lf 8633859947400709554314) (lf 1153051256375050252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 44535523155985) (lf 14020088513050675216444) (lf 98966247473176))) (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (node (lf 65424767508519) (lf 1153055656837546032) (lf 65424767508519) (lf 65424767508519)) (lf 16980353229) (lf 3342661)) (node (node (lf 14027202705) (lf 9298077843139431333934) (lf 14027202705) (lf 14027202705)) (node (lf 141300197728441) (lf 135256305746036) (lf 141300197728441) (lf 141300197728441)) (lf 860233) (lf 9663963152)) (node (node (lf 88255274414894044026257412) (lf 1153018270757289992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1044949476249747652) (lf 16577880243) (lf 6715299469142098378768)) (node (node (lf 8707709976289488437388) (lf 134150351650836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709085556937) (lf 2015470) (lf 7379481339386699038744))) (node (node (node (lf 9731907717) (lf 123158993305676) (lf 9731907717) (lf 9731907717)) (node (lf 35737953558553) (lf 9076897063737167347768) (lf 35737953558553) (lf 35737953558553)) (lf 1990885) (lf 3408215)) (node (node (lf 10182981059645284720644) (lf 9298023803242437673012) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 46734412161093) (lf 68726792478797) (lf 13087703092)) (node (node (lf 1035927981531652258) (lf 130851011411976) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 59928551661581) (lf 1135041812513980628) (lf 138548129792016)) (node (node (lf 4362477615) (lf 1153055656032239652) (lf 4362477615) (lf 4362477615)) (lf 12544308438262509879364) (lf 3227913) (lf 7527136356769936703512))) (node (node (node (lf 1155085) (lf 8264952087519248678956) (lf 1155085) (lf 1155085)) (node (lf 516157) (lf 114362497499206) (lf 516157) (lf 516157)) (lf 7315693605) (lf 3342691)) (node (node (lf 1761433) (lf 8265105220901695832128) (lf 1761433) (lf 1761433)) (lf 8412670172895966150788) (lf 1067481769849749676) (lf 14228676692)) (node (node (lf 828759099600830600) (lf 101164465455116) (lf 828759099600830600) (lf 828759099600830600)) (lf 8707854109071898132676) (lf 16577650871) (lf 7527091316375616405520)) (node (node (lf 3691421747) (lf 7674674293757002055728) (lf 3691421747) (lf 3691421747)) (lf 1540295949585891398) (lf 3326247) (lf 11543363628)))) (node (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573477) (lf 1153035865627951152) (lf 134702322573477) (lf 134702322573477)) (lf 1810525) (lf 3473723)) (node (node (lf 1140957193) (lf 7527136368864564609070) (lf 1140957193) (lf 1140957193)) (node (lf 16980123837) (lf 8781695128555888640080) (lf 16980123837) (lf 16980123837)) (lf 16577798375) (lf 3506553)) (node (node (lf 303139) (lf 7674476113383164837896) (lf 303139) (lf 303139)) (lf 57729259986953) (lf 7315529777) (lf 1008911880586788928)) (node (node (lf 59926672416781) (lf 96766955749396) (lf 59926672416781) (lf 59926672416781)) (lf 6510223439) (lf 141304224719069) (lf 112160387203096))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (node (lf 11437512784544570728486) (lf 7674737348549831868472) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 6376054863) (lf 3440973)) (node (node (lf 1220755) (lf 1135002771931119662) (lf 1220755) (lf 1220755)) (lf 140750441906360) (lf 7449976939) (lf 900827137522073616)) (node (node (lf 12148056197) (lf 107761266884616) (lf 12148056197) (lf 12148056197)) (lf 1044949476249747592) (lf 7852679253) (lf 9297843639466133225488)) (node (node (lf 11142328842871013457958) (lf 96768029491236) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 114912656949392) (lf 141304224555201) (lf 9297942723055982067736))) (node (node (node (lf 13490004101) (lf 15033172046) (lf 13490004101) (lf 13490004101)) (node (lf 4362543157) (lf 8707800059272789360708) (lf 4362543157) (lf 4362543157)) (lf 1990887) (lf 3539287)) (node (node (lf 99516071190661) (lf 1008905279020580916) (lf 99516071190661) (lf 99516071190661)) (lf 117111747322053) (lf 8389500973) (lf 12885450816)) (node (node (lf 12416508041) (lf 1153051256106614792) (lf 12416508041) (lf 12416508041)) (lf 130306155323595) (lf 9298262528114529304756) (lf 7822194185559232315408)) (node (node (lf 4362477585) (lf 1153018272770555942) (lf 4362477585) (lf 4362477585)) (lf 134704470319253) (lf 3277077) (lf 9298059816646293913624))) (node (node (node (lf 112709673787531) (lf 9298059827641410191404) (lf 112709673787531) (lf 112709673787531)) (node (lf 516139) (lf 9002947965552190685254) (lf 516139) (lf 516139)) (lf 15906709733) (lf 3285391)) (node (node (lf 117659959230610) (lf 1135017065582280776) (lf 117659959230610) (lf 117659959230610)) (lf 47833655336967) (lf 7449960527) (lf 15033172003)) (node (node (lf 1044936280432230536) (lf 108861046964236) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 8707854107422429315212) (lf 7986815033) (lf 7822284257551779889168)) (node (node (lf 16308936883) (lf 9002839867066505691184) (lf 16308936883) (lf 16308936883)) (lf 135254360342726) (lf 3408175) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p20153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x225c7c59d090e2e3a184c2cf0611050e0938142966f0b4459b4b2d824e2cb2599c2cd1665065e0958196869b0b441a642f1859a0bc217bc2cd05ed081e096820687a30b4c1e842f3859a0bca177c2cd05dd0c3e255830e834f04ac0d34b27859a2c9a2fec4370bf92e7e144824c973b0f241ff41b781e200720d8c1b1050e06da5cdc4a70619188626184f28447122411145f78c4217da5ccc03101252e5e33386518d5619421f1c531083a03141e843dd87c60f7216dc2c505b5053e090814e834f131c0d341bb824206ea5cac4c508390c3e16783fd061d128e25184bc8c371ad430d82829723119428643ef806201a21f5c3eb082e0fba17ac2cd05e919ce22a850c84470b3401c86728437088c10d828a80a3048402846a58a6e0a2a31dcb910c7519ce1b982f2834f07140d38071032d08de352867308a1014e03680af0135014624c8236800301440008052971b130c2864b5f971a13ca319cb5f0c652e4e2bc84a516792e4633185f4837706ec0a64b8f89ea2e3623285569717168c1454b898a5e1234238462d859a18b22ecc6630bb10c26255830e84630b3c184422d84620a141164b87876e156a2b0c333090612f205fc0bf01cd156e216844889f7158422b855a89f313ec22a84f8970b16342158079168e138c0d288f58d5e17ee34485fa8d53150c2a288f48d07150c2ca86a90d5e1aac34486830bf6149c05281a4970706140e041438922050a5c0c24b048a05e21eec3dd08392dfe1d18b7d83ba212a5bdc06d01152de62978558930b01e44c24b7196e225da5bbc63d0d56191a5bac3a3076a0ebc4814b738ffa01e442b4b71932216044c64a1b95b20a2c29b8206942f286450d850f142d2dbe062841c96db16f42274b6b8136063403681b496d307ac5b3c29d05812d9614381eb0581184e34d861296772cec08d81170f352ade036808c8d1f1a943474a518256063400e4237846e053a182c2c706091a4655b858114a119fe33f869096c707ec1454b618afa29223b9c129095211c23b8cb610ee615043b84b618a8615143c845e58bca2d7e35285d48c131a4c3044b5d87ae1ab4329c69b0ca52b362c68acc96b711c429a841c96b311042e04a7985f629e209bc11f161204da5abc2ab05691a6635685870b9b173434c4b55852616525a9c4250b2518e635186388267047c09945958b1a16525a8c09f0152029c4b545938b1a164a5a7c58d052e16525a6c49d097914c6298841c9697154c2d44093817e03a2048c0910016024a5a4c54f0a9611c25a3c29909c616625a2c66d0cde18aa5a1c5bd0b66129414f84310b56130c0774b418842111259fc42b09ba2b3259ec5bd0b692cee3d3811510812ce621b85aa81df16a42d5852f090e11c2075c0eb001a03ba59bc4c906992cd60f28af486230b3c1fe84ab06212cce24182ee88eb11d409943e187b60f8420e4b3188660df2597c1fb04992cb615182a502852cae0cc81f296530f2420e4b27892200fc17946358cc618d2592c52f0af117b6250830c8b9317242f6430b859e0c2a186c2cf061912be25384af03992c861678b20964704ec00e44ad96221a9a0abc157095212b42db4b21895e0c3258fc12902ad2c762a1855913fd2c6e1db84488c8b191435a866481b7036c070801c963311942ac4b1788660f9a58ac2cf06212c4e13981eb0579176e34985da96231ad432245df8cfe177a587c52f0aad2c3635286328cab1994325c6b50ca9173e2e7864a8bf31aac2fc4b0b8caa1ad4353465d8cde197232cc5cd0cb12c2631a86630bd52c1e2c582370b052c162a182970b2d2c0e26184f495e707a45794b018c1a1a6c3564aff8b9a184c11d4afd8316073257dc49f09792be60c584ef027a06ba57bc4810ab2117c25e46878b9e1a1a57ac29d05792bce13982bc958b09bc5624ad9825604b414547f3831606ca2fec2a509e216b22e5c3bb076e10bc2dc85bd0b9617f22e9c5d30c1e08ea3c3c2a915b11da64b482b48b9720dc3c3882915c21d2c423884f055209640ef858d056a18942e586a90ed21e7457987f309be2b6c2cc8595103210a429e884901c609c41f7836914952bce1c78af310320a840c581e302722bb41b781ae95e709640ef82a9056a18a42e786870c4e173434c86250b961aa431185d30c8a16342a18adb0b2e100420285850a1e0e222c2c58515e314a4577c56309fa16da576c139054206b2305c6ab0c152bae16882d308392ba61e383d895cf15b421f8ae5878e0fd2571c1fb15bd2b86149884e95bf062c150828a95bb09142db4adb8b1a097c2a182b50b2a25a656586248bfb17f43c3c787106d212e2c6829909be149c34086830ba6172c32286a90b321004564478781ea1e122fec8370bfa1e163ce8769822a1d2a2fec76901ee17f23b4c2ab055222422fec82904b2212c3c187870ed21e14283829303ae17f2425c84b100d24be4b4809f125d212e0ef8847109e212c28382930bfb15b415a86230ba617f430781c1050208ea56cc1f704752b5e138867181c6043a316c48d05e917be35185ee8ba3174431646078ba2181a2e2c5c50ce21142301c6890c052b560e0868115a71ad42fe4ad1817e0072567c3c907d12b3629385990d062b2e35586a8959310141c44ac784da2b1614d82bc9587119422e80f701ea15e2560c067021d2afe0eb85070a51) (ReplayFast.packedGroup 6 0x35e0c485010381035617d8a0e8007035c00180d499930d0c17d8c44998f105c20d837e998b04b46514cc386ae28e2660c18f051532fe26f8185034532f60fe8ade983f17042d94bf98a822fe2271cc1f0c86138a65dc259106532e60a08ab6996f01b404d4cb580e2026a659c557045531fe13182590fa5138e21584e318fd32c626181ae995f0d2404d467388a619ca656c28b031e143257cc289050e2be2655c289050e08a2654c0990039329e5b780fe8a7707fc29d4ca58856215a651c1fd003932861508adf15b207fc2384c818aea320264fc3470692065a57ccad915f20a2a64ec2ab0552226210cc28b043206b264dc1ff0515326622b84530af13136626822e992f0a2c56c818f08e1325601c82f69927004c07f4c9198ca16ca647c36f078132360388196991716cc63285b4991305040d84c8785be0faa642c50b08e1320e10c81b4990315c42384c7f80f231f61cb835a98f70f2c1f24b4d831e2d3263cc3a30a4d31de2848b4c98a7106c1bb4c2989ba30a2626c2890369087610e81b4985f03dc63b4c2b88762b925eec39318992e8608d8c528b1f0a845ee4419816e1062120c0c3048113062c784c08cc3163c330461f8b1e187a0a9c1e302a52b6e0238ba08d230a7c617457f85262b6a110c6910af615fc52740c1844203020a1c29f185500fe01f814298ef16d42d980f5094a15e20a9c50b02a62bf263ac5c10b6931ce0eb8b5698e307bc1604c6f85120a1409c81ae86e30a4c5e1436389e22ce213ec36306e2107211fc0fd160908f611f827d0479311621f83c7188a0fca060c0c10a652d7e2438b5e98db00b423e8132968f11f45a34c6b8e8a033c3984c6986d22c9a633c4a917193196252850c809f0c4c0274c63806a022a2fdc5fb0c51318613881769633127c2db47598eb2075c0ea875a8ecf2c6427a47598eb2076c3b34c5f859a0b3c19e4c5d82760102026c5e50099316e24e8560865b019419d432b865a0cac0bd4b4b886a0a8c5a54c598912121c1f24c578c26189a62ac4c90839314e08c873098a303ec00e4c4f87920f9a626c42306b515362a6855108e1312e22f84530ab931261a08339188f128458a4c45870a310e2e7865a8cef108c5e9867698830f1c20a4c3f89f628da61ec29103b60ad261dc23b0ac616da480c5430a8a240261cc5bd186530ae2188c2a986f10943174c35853e16ec160467d830a074c33e4783873e1e0a619c29b04de0afa1ecc3d90d5930c61cf8846985f16ec15f4c2d89fa1a22303c1c10c0e0e22615c5bf0b5530a62158598984f14d41e84c2585360afa611c5bd08993086143828502a207342d7824c834b06140ea81a4983f10ac33b435b86860d6a60ec061183709c40874c198a82161a1ecc65307b1305e2e3861c982b130c24384f298270eec5db4c1184d20af2607c13903fa089a606c3ab08892f9621882a50b7216ac2d985b509ce2f92603c2a1180d302e1dd8c09885e1122602c0831809301e0fd8139044d301603e801c980707b409c8176980307ec1154bff8c1e2ff62b6866e97f71da42cb4bf98852161c5dd859697ef13744b4c2b512d216625f7c43117dd2fd62cc864306b12fce04380bc97e30d0c1ac4bef8b72112a5f6c1f717c30a5c5f04beb891a0bca5f4c395157d2f9e215859697cb12940774be38b72113a5f0c2170c1a1ab42cb4b13853a2c4a5efc59d035d2f7609c822897b70a740f282c097b30d0c1c44bd7875e1a2246cc5410a8623625eac29d17892f4e3588bd18cc611125e7c08703652f36214862e979715042c94bc9853a07bc5e24b019602085a5e3cacb0c5d2f162de82c0978710a42a0859697232e4c2528b9097830bec1fc4bbf83ee186a5dec42d0895181e303864e9777173435646438c861ac25dcc6ad0b9a162a5dbc34d08392ed62448bb3835a2ec60c784f2975f0fa41f28bad807a1a4a5d5c4870ab211942794ba189360532141c1c10c060a0a2fac45f172112462488ba08bb317d418985d9009d14ce29982069753124401f82f6974f01bc59b4ba58996065a5d1c46508aa15725d0c03f05e92e261ae841c970b0dac55b41bb892e06ea5b0c20f16c10cbe250832e96c311ec09a4b4d868e133a197c32f06192d1e015820d02692d0e229830c967f021c1bd4b09862611f40998b0905b510660e3809a80a7071c02943818c2208ea1bdc37b08320e02582c1cb09522c7a57cc19308e1272e22e84f2938f10c42d24241848203fa253c4a71629270e21683e68f0f10bc1bb46b589060bca355c48316991a6e34d89cb0642270a351c47f09791a6e18d8315138d1a4e24482f287c72bac1f146898b1a2cfa33ec2991709055e09481568cf70b345c446798af62d8223ac11f08e919de2c68b468ceb2d0c59e459b8b1a166a098c11f026104d608f813485bb0b1416e466f84a21e1a0a5c12102950536090814c8cdb078c57c462f8b1a2c122cbc58d0b2d16662c685988c3318bc30c46638cde19b2326c66f0c99190e33786428b8f198c2e346618d121982320c6890c81183634d860c8c3f1aac30f45c38d56170a31ec6ab0c79130635a84c0882b1ad420a460f8d6a183a2f0c6930bc100263518008898319e426046618cfa130230fc67b0981114633b84508c3b19d422844158cc21052141c61f0505170e30e82828013170c00445c78b8e)) (q (ReplayFast.packedGroup 6 0x298a6bbc0970a1935d6217844a9ae710b41f24aa588660f9209bc13705b9291e4e68aa5041e291a6b8c29f0b4d2b3e2168ace989b0a8409c8c4c99070a841448c82972b31645ca84f29ad70a7c2df82c099b31a6466c4d6581e232a26b0c74f1ac235ac3a44d619aca358459cc29f0b762ce26b7c251056935b632e869e9ad70abc66784030802101451a80f501ee1d1c3a982590ada0aa41fa865b0cbe192c2e785d10c321a541c4823b0b12145c13c82b4999f0e7c3a744eb89d6153c2d643d9979a151c1ec4ccb81c6332a63bc271199d064e0c98c76994b10946524d69803e27325adc93f0642254a2cbc2990b2d2cb60a08b2c899f1bdc2a0870a86e70dcc5ad4195832a133a6adcb51127e356c4a94d67854616b265cc2a1035e32e40d94d65884a1d5a6b1c425109d3586211874c9abf0c9452e4b5196a229a418c8a849abb2d4449f8d5b862e250a5a8c31f064a296248ec4230842214a488c5cd0b1102964888b51014a02ac48e4377886e0dda0ffc1fd03fe3392094c127025205f2697c27101c62b0264ac12719290216042801c9a33109421188589a2b1094211878a99ff20dc08d874a99870c3c2db4c978542325a659c4250842219a651ccc314893256094817698e329dc549831f128d318624482ee96b7122464a42038ae2080a596c0df00812c3e64c8b0e946b11045d08b3b0e91277e1448287045d262e56c8ca3051525b609c8c6092d725b40d089be925f33fc659492584b21cda48fc25b0ee9242e14e8c7091cb346431748e3891e1562341c68312162392341c54311c514de134826d040d125e124828a84ff091413a424984921a0a054cd2f092e235201fc27f0a6e1c043828b3b01e203d42da8b0501ee16cc252803f013a2b0c2bc8b2d08ae04ec02d8a3502f6042c25e891f189200e4054491f87821584044804092232d4448f80a3126109fe29b8b3b0b6616d4671827e815302a44a880a5124902a6054809f131514de5b4803e846b002c04d40a195d62d6a01fc09d1222277c2da8b3b01ea2c1407880f70b6612940e48d15046a2b0c2bc845708d611b429b828b05460934497810d165a25ac01b803f02d6028458a8d59867a0f0a4b5c9110b6616d459d80f11586129407a80f70af211ac2368b2d046a3454582809d13be115c0e4853705160a8c126892f021a042c297817b097a2c546ac804105c225aa6acc091007210dc19c836f0b492cb66548c64925f28d4596805b006e24ba51ac17902ee019c25e49df99c607ca488c235053e16cc2da8691048a07241458c250d07030c6a942358d0628d42d985b501ea03c40e48d5904e224443fe823510d9244607880f50b6a2c1467182830e0a1c04654428384e204fc02d8176846b0a642c685b5160a13f468a809d03e621044088833193a06144888a0313be08d41414d59854e286a6a9c537040d28d659d868390da1ff426f81dd184a208c341881119c628d2341c5b509fa061426f81dd05321a0a6a4c27b15a930961368c24946b150c51a48e38a82238a51aca37038628d2292c4df1aa5125e1578d488927124c24b85249aa30a4c2cc4b01960235426abc0cf15d135560c282950b85354e2a185949aa30a5c2cd4d4f84e60b0a6a6cacb0b2a082e2fc85c30416068a6a5c4070b310d8e15283629a9334bc13187ca919f04ec4674ced854a0a2a1bec43306fe33b41be448b835a130c24584f28a0b141425985289a8f15b42c34afd95b22bf42d54ced85be0f0a5dfc25304752bf62738cec943f11542ac4365886610741b283ec921715144854971855a2efa473c03501cd233e04481ac849b093446788d4849b097c12a88e68407080c126493783c6054457e40a1926e25c40508a1e9a8b077c5eb4013802600340464d43802602326a0c13b02f534fe2a38429019e2f8269ec1eb182134ee06788649a730a5c6144d378276016c0c04d35824e04a40bc4d33827602240d84d31805e0232697c25f04c21f6a59ccad91671233e12c88ce893312640a64d2d838e07ca695c3cd0796081a5d2c28b039307245d24d2993fe070c4fd47678b6a16cc13fcac318c9070e2438766837f070c13f81be9a4f12140d84d258062039a642c4530ab12dd6240855896e71424642422b845600ec114496b96e602741e08b7512d5348e00b8011011534861518553086a16b268fcce30581347617580e5162d338e0e385b498ff347463f8ce29a3b31fc4734d1b8a822ee268cc40307e9345e2428481045934560ef81dd10f9344e232845d0af134461e48d0f85be2c5a686c48709e91a8630c86a091eb23d42ca4d0b879210cc16f83e49a13117427a4d0781f20072682c3c901fd340e2198b28974b01c45d24b39886e2ce42728cec9a0315b411d4cff844e123c1154bc385322f0a67ecc9f0515333e06f8cce982f05240a38c1699f70ab430d4cf9887e2c443258cf78712103c1fa4cf58a0e212a679c5790b6d33c621983769633127458c4cef8316078c0d74ced8b6616d425280ee8aa30a842a884ed0b4d33ae14481ac99d300bc0344ce7896e14a2672c3d10839338e12d87da99c307ac5634cdf944a28842878a2299bb063c0d74cdb851208ba66cc2930b2d335e65a828a99ab0a443fe4cd381c608b2650c50b0a123282668c4b70b1503be57580ee999f04fc1164ccd95d632a2665c553190d) (q (ReplayFast.packedGroup 6 0x24060f48ac681df03bc2d948f9812a004246dc5730ade11c246cc5bd0b6516a62dc82a30b511e1621885b301de16d23b9c54304be3362397c3bd089d1cb602e801c8b5701b401a801081df12942d584c301dd1ca621783bb08991c965b1857880230044568471980223592388c011192d1c2e0088cc48e0b00444c546fd8022341a0dbc011036d1b860088b728da3004465446c98022328235fc01115f11af60088c808d37004462840db8022036a2a6c0110a9919d60088c048ca700445f2463f80222942295c0110ee513de0088b48899f004433a4471802211c200ec011003911be1638d7a88cf0c3422e834c88c31e1441b42f180660bc222cc45909be137443a445991ba138443c40b9817233a221cc031021201a21d2c90111b2236a1b6c3c907c90b3e00881b3035e01b4591428785120a1c11340858d36273203fc01100fe0212166c3b111f1080e008820316e5099613282cd13060d444bd42cd86aa0d5c52e4265952a263c1a98a6a80230994008408d8ca618fa00dc1df0a55004604687050022347c3704011859e0b34008829d003607bc5b382bd0b762bac37e83a518be0ce4058836d02d606c21d2c01b00ca1bf21b6c46708b20db4279401b8e5e1c14132801a86f30a7457943758b7616d200dc4610d910046008838f0e5e1c1436884cf0036023c385401b8b76006c2da42d184820a2a132c01b12de16da047c425002f2f4c6c54011802210e4008808f059e0b3400b80ad0671023e575846f0e22004400b872f0e0a006c1ba84370e5210e4396839f09be2a8404b85070e31005e16882cd06f209941bd40118e5e1c1435e83a519b6119c22c84f71b421af400d82cf059a29ec5508a5f153a0c5c00881f11431004639287110022005c04789850d7d368635e846f1b41336e35e8cda9b431c4427087248d7b0b3416786bd066d286628b8a188d7b1af416682cf0672119c22c84f702e6006c6c8ca951abb28542898a969a4707c405e46bd8d7a1cbe00d8b3c87b310a41e380cf07b10e96691872f074a1ca2691c39307321c9235ecd910e090996233845904ca13da29bc537051511ae2dd83628873119c22c82d1059a348c1bc837b04cb10dc27a401b811a1c1400d843908c22bac21b86c91aba03dc2d7826488c3045c35e443988ce11846bb401b8dfa023423384610036143404b83c080370b3c1668339066e019c0b9817500ca2bac04687050036004423582cd146a1a44563843901ce2dd41f54d9b852630a26cbccf90cca11126b9c645088935ae15285aa9abb16cc4b7c0f512dd347e08c86c8978f11145e38666858716cc12282c29a37141c5664c2d8a8a2ba25d2c20717490d6e1ca835a97f707c45634b519a360dc255dc50d0b6d25be230846b01ee15e2491c5410de30a4c5fd46eb852e1da45e646e580c6043a335c3930ced0b4e3338444811b02342188aea811b119c22c808d089210bc279866b0e150236169846108b21b9404683bd09790236233845909e6004400b808d05a60efc19a86eb1b361af437886f78dee027c053896e8def24d405189228de3005c20c85b48dd72aec38546e588c20b4c22c83b7097919ae37586f109ba0e5454a42d388de1b9433582d3059e0b3419b8bef0dc21af41db870b03be0e3c1498d9b0dd630b42da466b859e0b3433583bd066d19ae5f7846f0e5a119c230845915d635dc21787290b6a1c9427983951b36137454a42d385a616f4227871308960afc218866b053a1c2c37b8ab495771374375472b8b7a112a389c5bd1ae91bde26e84df0e250b4e237846708b20b3c23582cd05a60cdc22785bf05761cb4224842d085e1cac2ab872509e6150426e8aa31466148455d42d385a61bf416782cd02de0cf2169c24f08b20b3c00d82cd05a6005c37e833d077a09b41348d8d07fe026c6b5856316f216f468f828d1ae61c2c5fc86f68dfb11bc372466b88ce11641b6866a88df0b345a8846f1b2e1bf2666c19d18d91b5e0e5809a88df1b5c05a831308dd2d4616784b71b2e2a12237c46f0036004400b83c3077e026c2178ccc925f066c4c746fd8dfa297418b8a928dfb0c6c18a8a688db7281c18c8a0e8daf0b3416786d71b2e2d4209bc02d026d1b5e16682cf0626118422c8d5d097a254a335c43109e5133e21e86f084cb2bac3828da30db603d438586fd0876107c2d985b70b8213f413284330dd6368426e83ab088a199c3358acb0d0e2d4c2bd852284cb1b2422c801108d6024c37b8557099e26dc06786d703f60a6c132892e9b471c2c37e843b083e118423582330ada15e46d084330dee133c61586570cb2192c56586690d2a2d4c222851b0b053686385846708b21bac27984dd1565367e07b8cf29b3b07ac5624d9b85a20b4c6ccc4470839365e1898cdb88c2116425e45c3854204e466d8aec8247048c09285c29b2b1a1c2914d9383da04e40d84d91873e0eac3974d73859a0b4c6b94d8f87aa0b72001c1050005363608680fe9b170a6426f84250b313626243859d16f118b6019862c97d70f9c5f583e891f30eac1cf88f89b0711dc6c14d878b96112a004c111022600222eec5df0bb919fe59d8a350ea917ce33f85f29b0b12441db8ba89b0706740994967833a259a6c0c4e109be1e2a6bfc49d095205ea6bec27b038104de23e8136995b0a8456f8cac9af712542e24d79841e) (ReplayFast.packedGroup 6 0x11121c6c2c5071a1c0a38bc63d0df60b1438182c7081a101c38b85b7071b13f437782c705920e341cf8d728e2f0ff4489463d858a1c0c21d82cb058e0b2437783f30cb6173c1cf838485a718f4169470f812a0072386c445073e1bba36ec435001d1b3e0c2860686b310bc6114329868e039a162c2c50dbe1b3c19485bd177a0d62367c42f08961b74162c6cf096e0ca437a82c5058e2a1452c84830dfb2c6425e46f59736330a367c3290d9e1c8c374c42f1b0e112236ac0db003a0bac1f343d7810e13c46c94359858a0b1c5398a8f16860bba046c359011a0f5a367cbef0e120ca416282c909ba10ac1498c290d5e1904367835887070e541c146cf874e0e5439346bb83ae0a4c1ca85070d110ca619483bd0da90ca635d86d5076e1bd437484310daa0edc16282c70b721b64367809100f22604194897c8deb1b541db86e90dfa1c24149842b0de91b5636a8be30e111bd616282c9075e13745fa46d58ab61bf436a86f48dfb1bf438686df0dde0edc3748b3d09fa0e3c16282c705921c2421584dd070e2ddc1ac470d824e1b7a37ec6dd089d1b862178b1a8dbb16f436f46d5858a0b2c2a0842916ba0dc2368c29b16c51b3612c825b04aa1f0a01ac0351a8603a235ec36918c11ae66ca86ae81df20643ce80cf1091003e00780ee8d37003c36a467b801e23e22d5c00f0b5519d6007872c8ca7003c46d45cb801e1b32167c00f059d01fe007807e8407003c1014011801e00422a6c00f0e31028600780a089ef003c37e41b7801e06da267c00f0dc111c600786d088db003c35e4469801e1a6a06dc00f01b5118e007854c88b7003c33a4399801e194a15bc00f0cf5068600784f6824f003c26740e7801e11c200ec00f00390066212843d07322f1a00ac3b90179003e00c86dd002a2efc0074019855e275400c812700320abc56c82a3002a025c234846308da116c2868d9f04e9006635c80e70031049e00a870d048a116a00ac01503e20adc38e801508d2118c0938ad90b96025c05b80af0a1a1c5c283871b0e3e0e7c4e6898703da1c3c0d085c10b462a8238dc2b7002a172c2dc8721012e1c7438b8507016e073c0f6870f10960e54604871a95e7137c52b42b7856e0054234846308da025c07b80f50a1a33ca52bc39f084a2b3215bc015056e00642dc85ca94ab137c56649d7884a2f4c5e6422785422d8a00ac015044e275600c86dc802b005404d8ad90572338a4e0c25f0de126a621b85ac8e1705043854247848e0a2a3c2c59d16bd1dce0e58c668e2b10942a186990c5d1c4600680fe8e0f07b45f947018056363a371c1d50dc51be602181ba86db10b41b644eb886e13aa379c4e916990cc61988b9a84170a5410546ed8242305a292c2950a491b9e12d8d008dc70a6465f46d9854a2bf236ac8db0b6503be14f85bb01de0dd2369c3cd07cd1b362dc87848d970a942788bce8d8b0ef4224445b88c6116c69a86cb1929172e23484630e29089e35c80e781ce2fbc113455783c606b2113c70102361b72096c5070c0d04a620c844e8033155c38382270d8a098c15780190df203f436c82a915f21ae404b86d302521bcc214854103ae1bc2094c469002a10b41e48c130ab500663b982270d8a155c38382630526118c22d846d025a006438886cd03b60ad4311862515960dc461486f30dce04a42e586b8825311a423180971aee2e1c36985b70dda1b8c2b18507073633e200ccad90aae1c1c11386c504c60a4c15786d5054e2f6400c86b30ba231cc57c86d3012e1ae200cc3f10d8a0a4c234846308b6006409383711852165437986e709a2045435c8d77010e2e1c2db81b1016603fc25e824502511dce11386c505561b4c04b81150d71172e11381150d89155e11382af056d089e07b80f50db209642e5846308da15e437c856d1352049c096855701c61dcc11349a988b611b42ac86d517b2295a3b9c2a117ca2bcc55945cb8e0e03d436c825901ee1be42b689990de6172c38084250ee609c436a49998852150466c45cb81ea1b6437c856d08c611b42bc8707177a1c3435c842d08921be414985b709fa077c5eb86ed0b961b9a386c46908c6025c55d45578db21be4379870708c6116c23685570af209642b6854114ad1b2e03284bc856f2d24362419b83ee34fa095c3bd0ab5003e00780e7825604b414f828a801f2bcc56c800f01ce0adc64a40e78536116c23685590daa2f64234845b09ea2af2007cad905361c3400782b70d721b5422d846d0ab21b340738bd9024e275a073cbd908b611b42ac846901ce13d451940e788b611b42ac819b015a2662007c6b908d2116c007801908da049c3658d3500c213d45ba80e714aa27044d482130da91b2e69a846908b611b427a8b7500c2003c00c80e71366049c08286cb041a08444ea470d95b20a6c3864be588d2116c27a470d88b611b42ac800f002a0274045846909ea1c3451986d517b3150c383470d88d2116c27a846d0ab2028c0ee870d13292efe095812d16e70a741454b498e02046436e4b23964624ec08289269647041c08189a695f3045436e4af38e0e137c3664715812e14342da470d8e1a150c38a4aeb83ee2efa568c39517b1294602d813b02ed1e0e1d887828ec336043ae84dd0ec128661cf83ab0fc1263e33186168b972e1c2e5830b13170bec546498585f60e2a4b7c1d116ad)))) (q (q (ReplayFast.packedGroup 6 0x294a5aecb550b4f0e7c1d588f08ae706340c7834c836707b40d9421f8b6615bc2b985b5054a01f436c83790b4e324421a84cb1746330410f81b480fb020c03e846892df0a444b747c98a8615043e44b55969a04643d0879f0f2a03f43cc825905560d0c21e81d70a0e2b44303864f04f617446394b53853207543444b4d9072108c402883b087a14b622285070a592d260c281d50c0d21be0ec81dd10dd0d2e15482ab113506561a58194963712841ff4b0784422aaa06bcd5301ad2be657c850c95fb0b8419d4af9831e32c2579c5a109ce2eda578c47f1a4d1c265c68708954b331c5524287850e2bb2575c3c900d200cc01883e68e131c242864ad9902618bc400460b8272182a17bc339067e00e425d82f6923f05fc48f817695ab0dac0d84abb9246289a52bc48714ad272e22989ca953b331c1ff4a17942e2a7c54e851715412a7e289851d153d295e5d981b093ab04e46558aec848f18fc12349c1852e210a4c3c0fb040d0cde19b8033067d105e20b8c528a5714ac5cf498181ba343a2aac5af130106b62aa81ac93031bcc329497d884220f2492c41b06ed248e4cf83d5140d247e24284bc91f3062c67648d785ca0cf2469c0330d25232e14987568f8731ac3a847c1873e0eac3c44769867e0ce424182f68e13063c0d946ed83160a2a366c5430edd1ade49287388d53098c48f4645887a2b422abc1b3036200ec31f4505899213a6039834c88eb13a4366847489d31b34131825f0f8111d63e7826111950a2635488d70a82234a10ec2890439119e27784e901cd0b4e0c58556857b119c20e41ad85d22a920cdc20119d9051e07d847081af18fc14540cd82f606b40d8847f176100a6129819a8013002407b809901f611a4220867f0052045c3d081e5053a062c48082cf02761e5c26881ad00ee02243cf842318fa1904357862f186a1ea2014c4410cfe079414e818b0e9e10f46b082cf027613440d6807701121d341c982d317b9002607e81990c8a03dc14e81eb158e0af41278009022e1b0c3ca87990f2e0ab40fb8c350f520ed40ec84250c5e150c14b86a70d5a1abc5f08ad30c1e18342e6868701ae08ec11c82150a0a159c5838029096a11d42e48450801307ac0cc8d610e861adc3a387310e8a0ab40fb8c350eae16343178543052e1c5435386ad17c215ac2b3860f0c1a17340668239042a162c0a384b508ea178c00485c50312186a322c0f71469182e1438bdf0459166e2c285bb0195161647c8bef019514ee2dc83628a5b191456844d78a0e2e0a23bc535018a0f421bcc4ed09ce039a0dfc50715a1061e0e7818681971d4c06587c30e122c4c065875303be20fa065c0cb10d5061e2de8d4e81a310bc20e40cb86f21c2429d80cb0b7a30e46718bbd0dda30fa065c3790a761c4c1bc87090a762cf42de88d91872203c42a8821052e10ac2b184fd01ea2ef44188863055a07dc2a38b930a5a095411d86110c2a182c5658603042e08542cd81bf03820344065847709ae061a29dc3790e12161429d46c785d60faa2c2c753107e0a4c2a680f50d8e217441883a30552096415a86250c52189c56586870b9a0dc443182eb01c21ba41f584b70a7a1612363c85501ea1b1c15488308d8f0a4c07a8831185209643b4453b86f21c2441f82930ea6248c40782ab01ea20c412c82b50c4a18a4565868706e2218c5c386e90d8e14ec42e49238526203c42a8c2901ea1acc41885d111c30964639472d8d5a1abc2e6868715e2160a1bcc37910d11bb62a1854111c10de647c82af0ea610943768709076a0de442e872d087a2f4a47cc8f910d1244e170837a91f320fc08d87528e430aac390472d9b161fea376c83f10d21d4c37688f910b91bb63a983b5101e1c2407a8831055a1cb442e8cb70136141c03986ed10c60df42688a571a92149a376c85d087a0ed44eb8d9d1041061e0c386ec8e5b203c42a872d0a0e217230ec913040d171e2e3861c91f323e440749159aa6244e22f846515751c2643587090f4923e639187fa8d8f0ecc1d188fc858b1b1c17a4009858a0022376c2c50dd91876162861c846f0b1411b4451858a11422e2c2c50b89171e16285c691b70b941f547098e1204543a948198a0e1cb2384c709107d0d661db83588fcb12dc2c447c383ba1fea384c7090f861c243a9842f167a16f446c8c2309fa0e3c42e8b7d0ff60a745b382bf0832091464947c38ea6215459e85bd09fa1cb44078bdb10ba138c3fd472d89ba0ebc0ec86890a4e09ec13b8ad48e4f11fc37e47258a822a543c28a988e47141c5bf420b959616346a88b55080e082a390c2a9112d1c7e1568aea8e3b32f457180fe8e3710f442e47098e1221a238bc43d0fc91c3614c8af28e131e9408b87528a1f160c2878b528e07098438a46fb99361c92352c29f06ea16ec61781c90d4a16ca377c2590852248a36fc54313811b1e00683d08d370ec4673466b926e13f4568463d894a319465681fb1a2515c625b839b157d14ee25b8abe895712ac58a43fd879210d42d2854f079f1a6c62a85b4871b15c42db42cb879e14ea164c5c1007d0b1e21e866a858b18f437d82c70dbe0b14381811901ee1b1a163c63d0df60b1438182c70e2e0b2c2dd87090dde109421e82c8859716cc1fe8a8e859318f437d82c50e060b2c16382c9071a16dc1fe8915082a19943864719873e) (ReplayFast.packedGroup 6 0x141c2e3882303da018409c827112da27f42548af88b8f0a3c1fe8623162216fc07b88688b7f10fc0df412990220a9442f812902aa208a094c28f07fa18a43438be9096207b4030826b025113fe013885f012e13fa2a8c60f0cdd14de12f8c3c89ff0e541a180f701ea327443487fd102210fc0ed85070d9d13060df828f0c9e17441fec25f18e5036606c80df00390b2e1e483fc848f07b412342878ca60b2a123c13904e20a1a0c4c3450a02134c0c484c0825303cc69b824702fd009e3d3802702521e7c09385bd0f5213745b484f9012227044cb4129804e1e9c3cf8bc9089a13e42268095167a16f409484fe889b0a7c21885bf16fa113227fc7b10b7a2f145de829b09f61ea43e48abc8587025c59e88d90b7a12942fa857903e20b0a16cc43f06e22c2c572411185561b7a013c79f0f361e9c29b855107321ea43d0873d004e1e8c21684dd08560a4c61486af0c822fc416a81110b0a03f41e4836d189e1074060857300e60d34145846508aa0a842ac4111852630a43538b1107e210fc56884fd0b6e0a4c61486a716221aec398879503be1c743cb827f02a6078c335825f0a862c944ff402789ba10ac1498c290d5e19045f8835b004e1a9c2c6854105b204442c280fd0e621e640ef82a90227096437841118c962c441a1843f0bf62b9456883850222044c2b284ff0d86171a31ec5050b6d17ee21f8c408aa31e9c29b8551052630a435985d109ba025c1cc85fb0d761e522fdc2930f76075c1558c730afe093c3e887c701f20a84322455187321ea229bc7a70aa214dc2fd87ab0f721f5a2fdc79f0a6e0a4c61486af0c82137421589c106b61e822a8c7a7012e14dc2fd87d70f561ed431e80970f6a15443ec45fb8f3e1e9c29b809714ae1e520d2c5fb03491ee62c887b894af1aec3d0463d83ae07543d545fb8bf625ba2e5c2a30b9514de5f787a885a314dc1684551872a33d21f4c42d07d111b623685b2843f16d42d985510d92087c31e41e783ce1fca52ac46d0b6d1cce0ed81df0e65275615284ed090216b20cdc18b03351cf61ca83af0e791f463e882590fb11cd64ea87b503be1cd24eac1d703b21ce24e0c73100f21e4a3f0c2a10fc11d764e080110eb92706008811910722fec36e49b998ae19ba38ac56d0e291b76008811910a220e400880cd10aa10ec36e881b1a32216461b86b10cc61c6236ec0110b761b7407589b91036033c42945c786020c0c2e3486f888a195632a8ae48fc7188c5698b828f5b242c168423d84ae08f23acc86f0eb1055615281fb02a919160f689d480230464008418d813606341138c928b4f15b438f4011822e108c0668441002219142d3867f107e025c21d88050a5a20ea322c645019a0b445eb8bfb012e10ec06682d108462952322c0cd05a21eb443542d1853e0dd434881c905a1004600880cd0846110433f883f012e10ec41d8805072614b2008c0cd0fc61914649871101fe004413689c08c8b0a7421186450ea61d1421d83ab088a03fc33380c315960a2c69c87570b762d92322c42303de30d404b86450876295660686650cce2c445658ad9037e207469c88608c8b108c410880f10ba191443547e399c2108c0668bcf0ea61d1421d83ab088a199c3288acb0fc634e43a886dd0ead03960fd855301ca08ba2c7ccc108c731d42e08c9081cb039427b41559982099c2c784630aea0554597420188b6080437647e38a8a355a3f0c13905a51f762b683f48f5b217416387fa83eb0e7c42840cd819a07d43cf40cd83ea033404b875d822e1d321fec43518b20ff20fac1f50eba03343ee87a10f5a138c220867f0ed61ea23d6c75d03ea1e8406687dd146a1dac3d6873e8fbb00243c947b98fb21ce427187dc8f5b138c398475d83ea0334220875d0cfe1dae1ba81c718691d760fa8009022e2f5a173c2e700be1cee25d833c83eb025c066cb5503ea033400485370eba1ee439d87e30f5a1c8c3f0475d801214dc08b876b0eba2e7c3c582990ec207543e08d1b0f1119f628381d50e1910365dc862e819b07d45aa8a5717660334404885910a21fd414c8507073e075452a41f596aa10340fa412d875610f41a1812c83eb002429b81f50c032efc3ca41f5801207d43c986010f5114de07d829f0b761a441ba85b3039215bc29b46018cfa1cc20fac0fd0012045c3a38741055a096c5ec829f0b7630d41ba85b3039e13f40e4856317060a2c30081f515fd2f660048bd78e821d5c163874e881b10345aa8bb3019a204c40582c70fd510365aa8bb316aa03f40668bd717f610325ebc83510c21ffc5e9c3ab055a10f41a18b498a0e2d22206c58d07562f4c0c282991b1619dc16386a7105a20740fb840d19f52f4e21187ed0fee191631785070c8a1a9a066c0fb0e1e03f40ab829d03de01f402b813b01992f3e14e81ef18212efe08b8742976707c461a4bb180ae05ea52bc41f14ad2e7e20f800f1a29295e0078d188c8b2c4432244cd899a0d324eac13908b6364c52b89d48f63137427087b095b3108c56c4b938e8601e43f544cd899a0a2a5bfc5bb12152df605b82c090df077c4374a9f8a3e2a7a3c1c3b50f051f061da87c0843b0a8410e49c18542303a380c28f1381086623c870083cb2cd40c581e5053a08625aec25b1a8d1d76004875c96ab2d545ae81190f3d2d561d58b5496ef0e7c41d4b6784ea)) (q (ReplayFast.packedGroup 6 0x15b41cf856e854710ec41e883b076a209c2838b410ada0e843324197831a03dc0cb8c330b362b140e786a501ea0a8c69781cf0f0610ec32a855f0ada0b4428383a10cca1a042228529096e358a168c7f7011e2182151ccb3087619541da855f088a1994325856d15ca1934283885a832f063412380f50cd50636123818d17f61e6c0cb82a3054211040c785c107ae1d72151cbfb05a1065e5fd81970f35074e3d087930cfa1ea20cbcbfb0daa1d7404a843703a60a8c37d8d21032e2d8a21bc6d50eba02540e982a3086e1bec0fd838d01f233f467246fb886e0a8c3888ca7193e1c1236acbfb01fa19ae41d87f1104e18160ea8507073e10f4156870c88cf100c30242d1888203341eb85c108cd074e421883b0cfa1fc20c6ca3503a600240c641d385a2074c32ac7570e8219f43a741d3822e1ea43c981d30da919363258cf91856216a1d0c3a119f1063e2da85b318ca12940c786fa8abf20d4416855f0fdd100e331864d159211120d4c5531a4206a4669427b8eae362c3a04247848e200412382ab080603dc07a881d104220540eb839f087a09ea201c2470805181e12c866a8b3f0bac23444a984b22332201c1190f2d004646e80110f99091e2cf8247080603d4401880b087a03dc4078095036e15b4254839f0e3a20342b7c655168112a615784410bf5100e08c8794875717d42828ce4848f167c2b780f701ea025407880d9048e12a420141f5875607d2201c1d70ae610ec1fa87f70fea0e7c211852c87eb10ec38b83f507562142123c56f012a0364078807f048e15bc07b809501b203d415581d70e1215cc21d83f50fee1fbc13dc50704b215b467c86230cca31cc222827b080a181a1fac43b05221c5c416856d11c2188c315864b0cc60fd420184448ae70aac42e88310ae61fea384c39f0762171c423456f8ade06fe066875d0f3e1e9421183ab087611143328b11037e1e822b7c56f0e1204643d086bf0e2e0f5c3c947178a0e0e7c0eb82ab0e1b061426b86070c0a10145e847098ade0aac07e83d703ae04643cc87a10ae61e4a367c39f10b515be15784410b8216d42d984a50ade04643d481d70bea1b542bc81fb195915be15784410b82119c0eb86cf02321b52233c0870b6616d4252856f08ce364a378c05701791b563c9855f0f411b3e08c87a88d970ee4387807f12251afe21d87168b3f046c2cf87428cd715b44cc459f82360abc5d08d610b3e00242c2843b0e9e03d43a3864f873e141c2b68d968b3f2e8415582af0eb203d43a787410e8e15ce148866a8abf141c386422f8b6a08bc2d9438183ee0ab46aa838089db150c2c386950d2e192c56588e4839b1afc0e644e788661b520d9c1f10365125e5c68453160506ce0d9884084170a5c2c68d4c8367208c054886d03da025c0e7820b04ba09440d9883284171ff4147881105562d5c31284df030a082a0d1c8f503450ca61bd8b3105d20ca2235c20b0c490a1e1ca8b52845f072424b421f96b6251a0aac03d05e504a62fa86730abd039602c801c815303940aa846b01ca055404384f11b2603940aa85fd010e13c432781b1091e1b2c0c782a503ce04a408080a9043e068458c8d330c7e03e413a815702fe02d44fc8a430a3e292a10fcc4b0aba1c2429785b68307020c64441558306055410f80e482ab03940948101030605540f68139054a0a1c6c98c6f035e16ac22d8573045e167c5b74287812a07b409c84e709da16742d0834d16de329c38782870ca6015c1bc8d7f0b6d060e0728b7f012e21040c188228b7f15cc20e4183825209741478183193a20440eb8b570c46183c2df8435106607dc3738869079210742828c3a8b7f04a412e81d7020209d407280eb1a7607b44ce41839082215c094810101522044411818303ae0aac14782b4830703f43118b1110be16fc43441298252060c07283630b762102327c1ed01c904a60728b7f0251060e0d9864f01ca0a94278808703ce32742fe853d19761e9c419885f1022141c0eb80f710d215b42c381830d2a31cc5698d7c836703d43d3418381ca0a943118ad30382060c0d9464f855e04a22f9c5c50d1a15222e9c26316ad13962f9854881cb2ecc072884087c707c4608424d84f2174a072c7fd012e03940ed8cd51022217c15582630c9e31ca09fc39b1309039604b82af0252076c66a80e5193a093407b813e849b0abc09483e3012a06dc02a8c9d049a03643678c3d0c46189c2728ad30c96173446388990de215b466587e511591b3e127810e89cb188c3138ad30b9a1392126cc9d03b60abc1268c3d0c462b4c30786cf09ae231c44c8bfd11191b3e48388ef17fa237a1f1cc9d03b604fe3de87e70cd61f4a072c095086e076c07e80f509ee1ef43f382ab09ae180c31482b5049e1b3c15181fb027e2d8c11580e5193e0f8a38ec55318ed1bc664e84e5118e22f444c8ae7118513960ed84d7120e23bc12c8d470a7a31da0cbc4e5032d0e362fa838c89d70d2400e427d89d610dc284850b099e06841e589a904fa0fb2367c25f0f95069614881a48d87025c2fd41298252215a335c1850a0e0704301862911c1193e28387e28c8b06fc2568d38825304a442045c784e22b02094c1290b8d17ee2e087668b8f025c43688110d76217a27fc39517e104a627f8097025112a622d824682530a94013881103ae04a4419825910be) (q (ReplayFast.packedGroup 6 0x684153800f01ea092464c828b16f2064406d86c7036d0e4e0178d5886ef1afc15384410b8208ba103c1a116b216ca0d0c1d1040e12ac00786bf088203d41248d13193206842198caf0136028425283930b69068607884410a9a0384175827d07d6106c1e581a1099e2c642da859d06fa0ddc01788d70785081e00781d10d7e1104103427d886610741a484e6840f16cc2db80f501e209f404d85f5040e0e4a13ec5b30b6e10cc2a6850b0a12038417581a104fa321c1f685a307862492222c4671059107e6b0843b0e8a2f1c3ab44019a56030458b43f58ada1f921c9c349196e01c45c5837c858f29140ce89f683a30b1c07b80f50726074435285f683a31fec41f81d10ae50e4e16380f7059b025c40742c7801e025c1c9801101ea0b1c20083f50d4a107c68c82cd088710ec5e3883487eb1fbc1fa882688030b1c04b80f510050b1e04b8393002203d420082c70d4a3464233864f10c10b1e163866a8803025c00884010d4a119c409441f812a036c13986e488030b1c4024393887602540db8055012e0044078844100fe0e4c2c884250bf607c405e838f178d0e4e1c9809701ea200c21d88350fde20b459c8717104d0e4e04b801108ce03d404b80f1002202540db8055058e10ec1c9866b0d4a0334430884f076209542b685070fca100c34f439390262ce440242c7851e0b1c3f587f70ada2384283839f19f2188a1c4cbff0c450b1e154856d137214da14acbd10c2d07062228b97185906362c286a50195005e2a286ce801f005c0c687f9001e214c3a8885b0df6138c3528866831b03dc07a8017001e24740c686a5019607d429c418d81ee1b5407a86dd0b0a15b40fa886e825b11144c7823a802f005c04b80f5001e214c3fc880d105e216c096883d0d4a0b1c4334017812e03dc07a800f123a1b5400b880f106221543fd885d072604b441f86a50cee21aa096c2ad030a074409640178daa004407a80170382063441d882d0d4a119c43041c181ea20e441586a508ce216200bc017031a1fdc1fa880a831b0e4c1a184450cca2c44325838915de30aa00bc011055e1fd400b862b0cc607d42224017852a202441c882b03a209445ab400f802e10842218cb30ff2003c6b086a50df5003e2108cb30802107c202885b012e003c0c6897d05562d2200bc1c101ee19a43a888630df610ec35288670ff20ed400b4669838203dc07a866901961a6429c46678e821d0c3a381d5055a2e0a29cc43b0d7e111433286670c962b2c615827b0a72275c2b688348cd31afc59c87310b0a10ec36e856d1856197c32c86190cd219bc22283b50e911cc63a2811b102d1c56421811b0ead1b3e12a8d468d330ed4667464f8876193a233c2550e2907062338097002203dc36780f50d4a025407881b700fe01540e0885b0ff219f443341c18daa07043ff87f7179a135e283839f09ad070636a81c1179a1ac43318699088907060c286d510c220d428381d5073e0ab40e046cf812e004407b86a50d9d1c762db85f517491b3e36a8813101a023c4eb4467812e03d407b8095054606dc02a84670cd62012233c6d500220a3c23382ab03ae097c36782b50e372d1422246d588761c6a367c1d7051e0aac12f82b50c4e17341c786cf0a8a162c2588afd0761119e3f5880b1006023c21e82a9088a2d1429b41c188ce070235fc6bf0daa28d4386c2090e13025c00846fb823620f236ec82702361d1a36ac20900221a062a6805b04e21a0235fc2090d7d1a661c78d228b2f1a642cb46bf920200421d8c3b118611a0604c82468cab0f344c040938126300227acc9909e90d6e26e835a8c9b0c7454244b9897212ec073461d99be18742898517154d1876558851d1551182e1e48d1c8c0310943d445f78ff621ac33e885c8abf015400e452d80da0072287c08703610056031801487430184601424781b2043a0c6c4211019023e1cf880a802306340478095036e091c00883a1110603dc44580f5110215b4443843d0ece0e7c2dd888f084a111433286670cd2192c67c8acb0b9a2b945e0850f1112221429e80e111b5135e20186b0811f091c008818d100220145898c3301ee166c137869108761d0c3f5808f102506360088247031a20041d0cbfb100906363008011848e063400883a1102e1d9c2dd8b1301ea207426b88dd11a22f4c43c44d7873e10f4212867d0a5a21d21ebc1d509ad033603f83b91a4500461eb818d0abe0e8406685f7002216ec3d645f7819a109436e87c70d7e1f1450c852c87430f5c2af818d16720e840f7829d09de20744128821087a141c1cf8425088a19946088cf90ada2052277c08703de025407e846902ae34cc02b813b09de02f40bd83b90df915be22f8c84874306342af8b390741157e0c68247102d0f5e2af83d7031a091c40b829d01ea035e0788cb5046a0a2c06b861c8abf0f5c0c68247102e1a941d0453988761fb4412808f876a023a1d0c3a10fd9114629c8206886f17dc22843d7831a063a1d0c8250cfa2072168c541103d072611a8068831f1e5c08b8744831b06340e4818e854712ac25385b6839309c404a81b701b201540874197991a072456185b6831f065c6708197048e063c0c641a99696038c15081a8831f0a8415180e301ee11040c782d1035309c40d4860a85a30a842e0818e854703dc2c2843b01ea0a8c3ba877d0efe) (ReplayFast.packedGroup 6 0x2402c8011012e1cc200cc77b1b361dda007c15301cd002602c8009001e04041c08119146a025c5bb8261100a20ec04a843d0a0e100c34f8019018e20fc07e859f031e19aa063c01900b2003c08c8101001228d41c08097100a20ec2838b77087a100c345869f07e2038429e8110803301640078101023228d404b880500120e045bb820909ce006441e866b038203f441f400f8012082402c800f03ea0df404b87a50f2a03f423a80c7051e31cc3d0862b087a0e7c2838402818f016400781f50f35003e02c8a3501ea03dc2c2843b001e046c12f8d610e8e07dc154856d052a08ec309860f0c4e1a540c885210b11003e02c8a3501ee161421d80f10012003c15280f50412209c0fb856d04aa005c0df84350db2031c2fe853311f2035a063c827146a003c152812d013223e429980c707f904b63a48839100a0eb421182ad025906fe37d8750802f15b45728d6d002d063e15284f108a20f541dc858b096e20da088c059037e17f43f8883b16ee0a8c0c7811103aa045a0c7c507022f025c4024111837e1a6c294883709620ee416f832c81c30fc4130858b096212dc41b806507720b7c151833a80330a9404384f10bfa079c5d18c4b0a1a16dc15b852f06f6157405b848f0361002600c800900b211043818563183d0066004811900b2210a004c1170012109402c8a350886025c3d2879501fa04441048475146a110c3d281bf084a1f643e7854300322fb43ea80c91a221422004c05903ea038400481170b0a01640fa80f5031e046c2338746831f119c41341178f5201640fa871481c3003c3d480e1022e025c0078c370d6617441e08794822f038404b800f0f5201643d587b50cfa1f62070c00f146a016602c809701c2002402c829d022d038600786bf031e0164070829d0012045e59a86ed16260902070c0590ed6038408b874f04f6358417940e1801e01643b587a9186e1ac4331860101c21e820d3c1e904d2308460840cd82a2080a047c4b714f1016600880590b760a7c1048375167216cc0df84a50d2230d41178245049200245928ced034e35c202cc011011e109402c81d3070209f406684ef01f609843818c370a86158c35686b10b6e173433184970b16038436584b7108d0336407885d0daa135c61b408f80b2074c1c0827d10d6204c07e84ef10c220d430287fe80b30334212843b00b2023c5e3405984fa02540e98381019a0e4c0f78087076a0e3c1cf83b100b211121dac42507d90e4e13e81d3019a109421d82610e062f1c2b1839f0b6e07c43fb8445092e137c0ea826913f503360e9827d10260e04430839f0a0e10ec20186170d1602542d3883507c603e427b829d00ae1ffc06681d50d36213a13ec1d3022e1d5c212801103a60e4c13e8703076a1a9c2b180cb15a616dc00480fd09fa199a1dacccf083d074e0e98537076a06fc22184ef0f490ed60e980090a6e14e41da8601019610ec21080108a7314dc00881d30e7e0024065829d08ce34f439b45379626074a285c6510d2e160a0e9c00f03a51416282841c83a7074c3ca45098f3613d640b84e7819e20f2260c6150c2e173c32e8cf68957310c1c5445189e22cfa221c709088610942c8843b03ea1e841cf842088870df40fa87a886fb07d40df8b39012e1e5421d879b0f420e7c283837d0781016605e805909ed06fe04b81f5070206fc3ca4421978e1ea202ac45b00aa07b405e43fd95e616b21f6c43b178d07d60fa8b13001d0f5629e85450b5a10d441e411183ae04421bbc29317ed07d604b83d503ea2d3407b80f507aa07d404b870906ee1b541f6885d0982203a1f6c25f08460a3c1f681d70e362d5a1f6c803052b15b414a866e87ab0d3c1bbc3770b221104361413f887e04fa0c8c28f03210e8613883a087830a3c1fe439384120042063c0c708a10e06080875c86ef1c3438483771072025c147880901ee1b5442881f507fa141c1be43778e120ddc3808843012e2184409843d073e141c0eb80f5106a06441bec4030c550dde00784f1010e0a940f385fd06ee02540db80db05d6015462e43779746312c07b80f50a1a2c942db42f38d62198c07042ed879615620c6c06305be0634624427d8c5e1d120e0c421087607020cfc27d12d6067c4b3427d93a224bc51142079476293c1ea89a683a316ac08741a18a8a219a0c8c2a91add063606d8d1081e7244434240e1887a1c62020c96304262622007c00f03a2010400880e10d4a346407b818d01ea11041e087c10876110c5e3856d04aa245c48c881307021ffa020c00f01e2074407b818d01c2024407a86a50d7e11042a683c10f820104079805b014903ce35f841e8083338c15c81c7038a286c2db400f801e03840e887c108820f040f987591429003e1bb800f008203cc172854c81e703dc00780e1086a01040c885b705460684019847105e603cc64c41a183a2038422083c10f8216dc07a8c9915f631c467f41918a0a10741e683cb08e20bb42674041801e0744070844107821f0421a80910132036c1f583e70a9e152c1e684cf08e2016c2db85b50d7e003c1f58d89021e01040b28d9081c3064407880f50d4a03dc00781d10d7e1104151827d083603842a68b7b06fa125c2db8ac309e903861e5841b01c20bac1f58b750386331c1c98cf0832303dc0c882070d7e068415381d10492335a0c8c2070d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x181c44a408d887e0e541a1891b0829021603f80f1012a157c0f380f701ea025c45d88c911560ef4370855b16da312445a88c1114a0b541ca843c80ff03c404a855f03ce03dc07a8097011a0214101842f077601fc611855b017a11040e78443114a225c46482a90ddd110e17d88a1112a181c45f4203812e080c17d88b4810b023407b8097010a1ca45de85b5040622d445984fd073610fc255823a810b02340f380f70b7a021404b8443181622d2221c0f5012e302c1fac893116e227c30388b2810b023418980f7054603d404b855b0776080c44988b5096e15b4042898a811b03c404a855f03ce03dc07a8097074e0234221889b119222fc462843f05f60d0c06d8385021e192412785cd07e9110e1a7809703ce03dc15180f509ba10ec543880f05f6202a220c8c105f622e221dc9cb171a16dc5618c9909e5023604b80f7074e079c21d84dd05ae03d43b385bd087a22944508541078e0d0c046443d89ba109c6cd86af0c822fc444a8607117510ee4648cc9117d09365fc824d0d290d2e1a5843d0b7a10ec1a5843d0b7a2ef4220834b087a049c3ff88d90ac61fe42148c19177618ba220c26104aa1e4c07a87ee887b1fc421e8793088204543a0444186961fdc3f880970fd611042dc87ff0d76302c3fa444186961fdc04b87eb0fe21ca43fa86bb088110f61a5843d08832fbc3ff443d81ee1fec07a87ef0ada09641548293087a238415a87eb03be025c3a0443d869618943138acb0b9a366c3f286e90fe902b605681d0887730943f644258532166421482c8884307a421081b4884716ec08c442183d210840938812884307a40f587eb0b7a07c40f581e90b2232dc2108d7509f1108626f8997172635d4404441f88a63422201c4df09ba21c21fec7f509be2162129c25303ee151c58043f39772164a1eac9a1020624d2142c28506f90eb633f80f5067609640d4428582020f54131826107120eb414280a90b8216cc2ba80a918ea210c0fd8107012e32b407c8b8d06ea1c3c26f805712bd0eb60808b3a850b098c1d6408385420a2c382870b01060a120c1ca9f142e14642908ab882830a840c18141176a2cb2142c28519d50f3e1498968817702ec21c408d884e0232165c3c908620b2c1e74009801234ea0d9c009036502a600480a8804f002401343ed80121a0a1eac00918fd0f160048c9c878300243d743b5801221ca1d8c00910d90eb6004878087530024481439f801223ca1cec00910d10e5e00488f6823b002408e439380121f6a1c8c00910ed0e2600488d4870300243f4437d80121e9a1bac00910f90d2e00487fc86770024420432d80122132179c0090dfd0b7e004885685930024432429580121d52147c009121106ae004885e82a3002445e40cd8012229a065c0090fcd023e00488de810b0c2464c8afb1509017e14781b0806306ac49b81e300622bc40ff81b102d60332018c1ab126e078c13e829d02a200c404780f5019602140bd805f00810a363b882948197025c230408f926e078c0a8831317360efc05a817b164e356a018c031010b04ec020c09909ed00c60d5893703c609f414e828d03162bb40d88621090e122404b800902a205e4135802702f613f404c80fd09ee0a8c065803100be11840428201011e04544218839102e1a240518040811f023c3a742958f8626f2100c2010e960a543a64201840221141ce885084030ea41cb88468357025c49b8201053a0a840d581e302a20a7c0bd8177059209ac12784b10012009c16f81150ead0b7e27e828d05e6150c16f8009004e137408a874c85e71d146a2881a85bf0a345dc8594859312c427e884310721d2440b842b09ba0ebc35c862e853f01b40568d30852b0ea41c8874e8403078c49b8151031608040368013156e34c4167813b051f188423f817a84fb062c24587f284f711a4124c1ed0de109161f98563078a14142db4229861629da072c09505460e3407c84f707a203943658afd083a131425c41ff88fe18820dac009102106a60048832807f002458980f7054204e404e803f0b8206a42ce8cef16d506a60d482a1027209c42fe8c77045232ac55b81b7036a01cc2d081fe847710fc1e382fb07e508be04b8009015217ea101c0971161065e07a8097032e03c410140558012015405486c2843f0024411405580aa066407a8097032e03c41018bef054d080e1458d530e39035e06d813b01ad0156004805510d201540f3886b043e015404b80f50e42203c0eb825f0dbe1bac21588630406215202ac055043e079c07a80970696097c1478835102615b40fb88e118ae08ea02ac1e70d86087c2a1825f01ea025c122824900aa0eec1de822e80ab03c402a870e84931fe430387ee848b025c2a1825f085a156c36283bb045f0914155822e80b301643564245900e202425b8bb91b3508be0eb83c10afe18a426e868710a215c4422421f83ce20944108009043e208a06bc17b01ae088658c8560843f03d404b88151002207430386bb103e206c101c3bb0ab507d6030870683df16741f241e780122fbc05441d38b5e065432941c1960e14f433c8221155906fe10f81bf15260c8c53441bf864e357a0c7ca27014e2562096c58113f1046e0eb876c8233002401f411180120b22070c9b90321035e1f58af702f5031e1c4819080b31734668401189be137443d40098d7e) (ReplayFast.packedGroup 6 0x65e5b180f90c7d063607b8b3a828331c41248257128504fe0c084a302ed02b60568062822f28b42888a2e822710c405440d586da00f456740cd89f603ac146408f81fa261a014c029035101e603c834a810710a40678252802b020c04782df027e00540a88097019a082c155834b09be0a4c0d580950a0e0f5c42585ff0c060e3c1cd8acb0c5203942128b57031a0a12047c13f04161aec0d5408785560614235896e802b00540a880a9010e1b0c0134087827e025c00a80830202021c1e28151050a045c652829312d2137416f40878106005404b813f02a202a407a8027010e0a840fd858e810f0a4c65281b505be087c0eb82ab09ba09744b4408382a20cea00ac151015231d40f68087011e054404b8095027e00541c980a908c607b426484cb0986020c6998389003a11a45b7839708660502047c1ed010e023c05e8065011e07b404381ab012e025408b80e50dea0e6c506827b0225023e04b81ed022e0544054838f0772039437a8c75011e0b2406a849d032d023e09f809707720e3c0da81ab0a0e045c1498429011e2b3206ac0970bea021c0f68b8d03460ca4072830d071e02d40d98196811f07b404380e5027e005404b8151015231d42e0828501aa023c5cd839b032e147455741d584ce301a00ac0150021068e04383b9065105460548097041605440ab824b01ea0e341f182690b6e2fec0f8829d0ce61dcc2ac813f03460e441e0854304c2293a0d1c4df03aa2acc4fd857d1465054613f81f117f6082c04a80a90762087c14b8543048e0d2c0a884df03aa06140d184f704d204bc02b8176848f2fec10f81ab01520ec404b829d04de13bc1f1824f073a06a421f824684ff07c45fd820b012a02a41d881ab043e0b7c65285070c5e191426e839504fe1abc21f8687073a148c23484b102762ec213fc3b103560d2c14382de84df07b457a420b812e06d20a8c097036a04fc5fd81ab02a20ab40d4415189be0a640c281d507ae087c2ff8acb1a96082a047c29303da05440eb82ab14061b7c4b4808f09a2137415083a9010e320c6608c8a80c7018c1de80bc84af0c6c4a94249864e1932123c56d09d9091621889d4847728f4522835312f108be1ca8688840704e44ef822683eb10c42d441b3865e2c642b080d8819b03341ba81d70769065e05880b5142905061ec839e827f02a41d84129883e1a8a08bc1d7036903360ea81db0199044e0d582fb0739035e01c86b48023004404a80f10abe08bc06b826f048d035e07880950abe06dc04b80f502ae06cc06b810f007605da06bc273045d004604680d70021036636d893281af0254078855f01ee015406c8c1a816324cc507831f14410046605808d0162079c421801109f2039406b8a95016e02340f380b1012a025c0db80f502ae0a0c1538196816302c41dd81f4816302c4078845b012a025c0db80f70ece044c2238248822703c408983ab0b6d044e5618c27176d035e1cd83a711e102c62ad80f5012e079c0ab80b7012a06dc05a80b10282035a072c32d011a20dc0f381170f3a0cb409f8ae10252045c02c82ab03ae03dc1018507022623b4072887f0fc62382089c2ab03ae2124214823b0a82044c475423b8c0e20a2101c8e911fe23f430388fa827f0cb408b8095011a04fc01380f701e2157c56b8054827f302c1964129822e03d43ce4117908e0cb4080805903ae0234131811717c616e42e580b70b6609fc5014117865a016442786bb18162112072c32d012e055c04680e50fbd03be26f82990552076c12b896881cb03dc1d08054811b023425b8bfb089a025c2de8b3d177a1d9c09480eb0e5e0e9407789bc811b2fec04a844d012e0b0c07b846900ae16f459e88d919161ca45de8129094a0c4422a80eb0e5e0bbc25e8d5b01de0e944dd4059802e113402c8729121613e404b808d08062ad203fcb3d1722236202cc5bd002f016400b809700fe228c45088a5085a04ac44e839b05f6302c21f889f06860e143248659048a0fe2042cc0b004d01fe04b808500fe04ac4034085812e0164407805900fe0a8c042855a81ab2c6425e81ed15e102160958097016e02c440584b705f6035454281db163212f4578834a80ff005c04b880c80b3005c04b880d012a2fbc216855b07920ef41dd80b7083a1bd45ca8b37069a0ffc22a8afb0c39005e03f82cd022e021400b809701fa2fbc07287bf0f661edc12c83710a820162072c0fd022e021404b808d100e200c25b825716a1023604b8bef1025021604b83bd17c6113c224842f10260f4c4058809072a1374392407f80fe025c405407f822e025c03f8be3010a13f42db856305b2204a042c11700fe2f8c21f83f107a6025c0468085027e10bc07288130c0e200a09fc43f027e2b44404413f8c8e2b2c4048d9b102502165f1809718160212046c23b188604fa042c8af11522b442568d9a80ff025c1c783bd00fe0d0c62282fb100d01fe1dd80971011005e04b80f7012a03c40db855f002e1d9c2de807f077a156c62488a3007a171c02a407f812e01fc4034017810a01fc07880950abe025c0db81e701ee03d404688af113622fc1de8c49087e005c01e85c7111d023604b87670b7a0f4c042807f03ce03dc07a8203077a1b8404683f4840722743038890811b080c1a7843b0119080e10188a0811b1374214858d078e02343538bca8407)) (q (ReplayFast.packedGroup 6 0x87c2a1866d119e2d3c26886ed001e081423841a783ca32f40448470832714940a8c901043d03ee07d82490356206400482de81f715b438f86a116b9023e39181aa805306ac0a880f5052a0df401485bb076203ec0478261158e087a07dc42103d61c8c1a5408f8052054414a8269034e16ec1d881ab036a0e340ec850713fa16bc339825d0da22c7410f402982a2091a004c009196e06b448080f7035a2ce41be8009196e06e421083a5005e02242d580fd052a087c1d8834b0052077426f82c907aa0d9c681400981ee094c07b8295167208a404780090866340c657819307862bac052408f81f603f414a811908420ae40dc8cd7122a023a114cb39052a0ec40d58ac708421c8c670834a832703dc14a81b9035a2ce421081931a062b1c00441ad81ee19fa0c9c347037203ec07b82951672108456381b90842051c17080fd0012342c68884011a4a064c686834b0762137c37b400989f6002407583ed12ca028c4d1417f82fe009c1be8b87035a1c9c57b86fd05d2088655285ab07d5080e19f8a20835b0df4013842f0e562e1c37a808502fe06b413a80fd06de16120d6c37d004e2e1c37a842f0e5602140bf836f067e161407e847514910216042837c82ff009c1be8c0b004e0df421781ad083a0f3413d82290b0a1b8422486f5194e0e04175822107c20f740348471040607cc133817f049607021c0c02706de1c9c37e837f04ce16ac68b436f867e2a1417d87a086b3254418c8a82835b009c1be841b1a3a106c0d6834904f610bc15184f701fe0374369865506ba01a437e81408197077463c408d84520e0404680ca845316f46ba8026811b0df40468359004d023617d836f011a0e2411485bd07850dbe17d830b151d0b3e1ae83dc8337062c27882a503360b3a1a6c93305cf0c645034283944208c65038317141d063e0b78140830f06ac16f817989c60d2a0afc7330e7207743d54157931a25ec18b897e827729945408319129d01be03783a88217251418a894c815700e45c24037806e042c08480a701460eaa01bc09d006e32dc055810d01b7029c0518920815700dc09d809d039e036c3ac80ab013601cc216841d079632d465b8aed073203d40ab810f1582057c0b688e301462dc20afc1790e4e06c2055c0370276036c0e7809d0eb232d465b8aed0732028c05584fb1321054e0ec88048277061c06d4037806e036e0ee81df06762c4c1a5405f885a036c17283e705da0faa01bc15f0d02073c07b803703160e142a682e70dc22c4c09d805b013203d405381530732017c6898b79069a13cc05081b1085a0bdc055844712c1017e1cc82e70276073c2d985b7160a017c5d384cf00720ce4223841d0a620f2c055818e82bf073c07b803703160e142a6813b00b603d404e81530506326457d8579027e05ec29a852f0216057c1f48231077e1af46994283806e0e640e780f703160e142a6813b1626016c07a809d0b6e2c14528828302f6042c3938af70d560fac69983bf071602ae0ef8288806f153402d80ab085e112405180a7124200dc1b7892b12aa06741a543ab83a22482055c09d012202ac0518983014e028c04e80910132153400683bf0cea24821d4c36106990e9e319804e874b01b40a3809a87430e543a7424984920a52088c11105290e7e25985690b11057e0af816102810e6e1c3833f00350a6614c834a872f011c24a85ef0c722b6c283830487270cfc54942b793860fa425282b6872316d42d983650a090dde215837687172a2c54c831514dd0c962168bea86270cfc55542db86260b6a000c31300010c16189830481cb0c940724049809203921c4c39b01c90e1e1d980e486470c8c07243218642039218fc31f01c90c7618e80e486370c6c07243198632039218bc31701c90c5618a80e485ff0bfc07242fd85fa03921c2c4af16290d6e215835a859716e41654055855e0152196c4350659005e00b801486eb07b4287436587f611da046c08d002907d60fa82a680b3016400a41138b960a9a06cc1131acd02c607280d9166602c21aac38b08160e1a0c9c18b16e5003e0c9800e86a70a7c1db80b88307133420e404b8096039208bc183142e045c50b85150a3628c21a8c10f1646009a118c0e5097a08c46ad43418206255a19fc4b701c90cb62a58c7a837f06fc1a080e486530e9c072432786aa328a153c0a9054d044e0898431054d0bee17d80e485b32dbc00e42d78e2201a2166c6a90d6d050619f814101c90b0e11d897306a225d2156cd5b01c90a9e14a82a708462cea153c0f5054e1a040da42a781ee0a9c14a81a903b206e408c859b075a15b415685af058600fc0f942c3852a0eb40ec827113fa141c0d542ad83720a5401f827103e62802153c42305290a3616b80e485170fe420483f6810f137c043428798c60d92142c01311cd09fe1e48b9484f7340c07d860b09d509be3a28079103500261be8009043d0976265852a81cb0cb4072884f0862112c19680e50b72213a126c25b0a8209342c340e5865a039441b86e916da0efc046832c81cb0abc0728461065a03d441482a90e96164457081df04b20ad43128acb0dd2366c4224257885e0eec6114253802a19fa127c19909be077469442498b3604620e6c42b06b6190c6cd407580ea0a2a0d9c4cf0399069e04b81b3034e091e08c82948367025c0d1c0f50cfd) (q (ReplayFast.packedGroup 6 0x146197845300aa12ec48f801507860efc024848509061204040845300aa12ec48f8015090a120c23f848100a10206026804500862792026c185031e041c02689c506322722026c01f009a2d82028c42f032224fc0c2810b00a2063a02cc2e7141d012602484bb013a0f0c1df842f069e0154242848308fe12042298473061a064405c8081030a063c02c810b0dae0574053892b128624cc4ab811f041e067466684bf026e178c29f846e814f029c088410b93ca0c644964081809205cc0b1808113b502e60248483017224fc4f180a702ba281a05cc049090605cc0b1808113b1012625d80550906120422981510172064c1868049030a05cc513404988fe120c04e83bf078610bc0c88453061a05141a78485090211cc0248173137e27e404d81b9021610e4110822d051209645038a0f1246011c0974049890602741e18453061a11fc1df842f032212140c78049127e01464958943005a2d842f185ef15b606e404d4049813a0f0c1df834f090a120c23f848108aa0124021809f034225ec4e2806f16c236642f185ef00a229c411083648343114c1868485063227244bf8b610bd618d410c85ab135d064e25d809d078616f405c419180e601b41bf40b9897602e20c7c93b14760c64520418d86322a3a0c2ca6f15160c644ac4151828a020205cc09d078635d41df4081813a12ec02a8485039e05dc23f8037017202040cf834a810312ec1e183bf085e11fc22a8af11a66020403782d880ab015419781510906063452c4151890605d40c6893f031a120c23f8a6b090612140a8818d031e271400f85131b0629b42f185ef0309063e0b089e2831b12ec0c6831902a205840ba848508fe01644f289c9199a010c2f185ef0df22a2454786730b5e06e424c8a8c831b05d44a1816102ea063c0c6892c831f178c0a88175090a11fc0c78ccd12a9063e0ba892a831b054402385ef15b606ec0dc81750ce6255a02ac485011605d42418055139a05440b0847f0976251c0c389e7152a360c2f185ef0df22e6c54b418794ba251c18c8a7681b3036452f40e581ca29820c2cadb037219ca0a8c17102ea12ec2418b43023104be01682dd0c6218dc2f785c9029604d44ee8213133504661a68a0e82230c6450740fb92620c6450640d994f60c644a4405980b22552054c5430819022e00484850152114c25d847f0906022c06c837501f600541c4883b0696076c26f8a09062a0c3450840fb8152095c06cc4bb07120ca442840a989760e2419483870f1212ec1c38295071e10bc2248294811712ec1c4838701160a54054828e811712ec1c48329070e0e3c241847f0902114c07d8111082e1e1c1bd83490f1e17f406c808b050e1dbc017830d0f1a151401f411188fe1204085878a81f712ec1c4832908fe120408889c701f5044625d85b907122182085c5b9138d03ee394890481cb0c641918a7c81bf154c0fa40cb92aa0c74543403f807e29fc4a6831914c502de35e859d175d02ce0d08824815f0cfc553409592aa29ac0728aa680eb01d420e408f92aa021e535805986322a1a02ac9cd1ad200b449e403f807e296c18e8940807f0c8c08540258a1203ac14489aa802b0054605803f00aa07b401280590556073c013808704c60d2c15a862315a60f5c4284087807e0154043802680ab025407b81b700aa037c60e408783da00fc0128059039e021c27e85d30556188c5698b830695021e05b85b70622021c0b8818e810f005405b8be3015e02cc01f81ed011e021c1a8408f89f2098c11d83270585021e01e867a807f02dc00a81f103da01640e7803f10860a6441d8507045e302c41c403f97c60052014c34b09c20ff2012c2910695005e4d981051495003e19f85888013005414a80090cfe003c004821f031a0e7407a81a9006e031c19d400f852a002433f800f007e0d2a007c0150012003c0d181a8801f002419d800f03b60ec4153821f032218a434386230c1e2c4412881f701520a5415482f3002e06e433782390ac615ac2b385b709fa06ac06583a309b6135411b83550be22b6a00bc233001e00241d880a90676076c153821f0322188c3078251052206640da81f3030a00944b8890d002e09d2012c0090676087c0c886230c1e0944119890f04ea002419d801797fa03dc1ce400f80120cec12c80090676076c2c882a9187a188c569800f002e06d40c281bc802f06e4004820b0221003e17980090676003c26f82a9187a18a434381db004a13f429381ab0746005c14a40258b22002463a400f83b6137c1548c3d0c521a1c24982910c4a2b2c2ca85f9079e101c20286230b1a069404381850dc6009430d847b03f204d42f185c50a021982004c00f001207ac1a540098012003c0f8829502320aec34883b1011e06d2007c015052a2b1c10f8c35076200240da80290352150c00780fb06f9003e563821f186a0ec42a18029035209545898273049e0d2a004c1ab012e0a5401481a91202087c0fb819302a2003c356860d037210841d182550a86085410b812f00120a745898b3503161bb416981af06fa030c2998241074a323c081802f12990026480821f005206a40c9859104aa054400786ad0b9a025c14a8543037210841a58187049e0024139839d16ba02320a8c193052e05420c9c1b9084230d41d8400f83260d2c0c5829d0372108461482df034e) (ReplayFast.packedGroup 6 0x5e0088177002e005409880b70092085c037851f00aa3572024c5ed002f004410a8015002e28545498b9b0091005e008801702ee04c405b823a8093145c54b4017802a28841908a06802302d40c2818d002a012400880170232027405b8200802f005c0c2818d04aa0c2c22e84e90495004602480150022120c244861c802306140c6815501b2061402480170322063400a8011010a05cc05b813504bd01260c68055048600540c2818d0092072c0bd8b27023501261218015030a063408d8b271afe060200bc18d0092015400b8185027606340288048802f01241978049031a061404b82ef012a0804030808502ea080400b8a4d0a26292a00bc105002e144c5cc89b4802f2e6400b4095809206340c2809705de005408c817500c227e40428061002a04145cc899e8093025402480150486187204ac18d030a025c17780b5023501260c68185016e2abc0c68185012e0bbc00a8049016e04ec04a82550172145c12b4095830a079c3104049831a09741188049012908c628e818d002a090c118425d802a187212bca75062e2a4204bc453012e16d40c2818d002a02dc028861c812f025c3394243831a2e6a0c0c17b0302090c58f4255831a0c32128c3e10b49092e0c88b288403023c2898a8904a229b209ac4fd0c3900460c68010816f016405b80510346272a05bc24b0f0a02dc09a820104aa0c3c12b4255826a0efa125c13504270efc0c940b7826a02dc1df8214826b02dc09d8255049604d4109424b861a085205bcb2718c21a4c125800d04ba09fc00a82551762090c05b80111a0909fe1df825c84f72884499831f141d09760c98c6084972eb4469835084471d640f9828283df092c520413f82ba07bc5ca40b782ba1af405b8b94826b02d400a813b04aa04d4107830d0022046c63486bd175a122411183db027e05ec121825c84e71d0c08a880484bf0d044da425d8b8609d212bc313153615ec549425582760142103c25306160f245a18155040d094e59982ef05e2114c1868140849f06445754187830e093c49f83151285094618c8956849f061c18e832314b1092e5248317147509260a281f4848f064c1e483bf01a30d74068424587460ebc4284241961a0b6a11dc5210a3e2a9a11cc9af135a0c5c4d8422f84be12a20cacc550329081e0c8820700160af2114c05101f62c6a110c3c90409087e0c8827e84330e843a64217941e285418a8a06842b085452e8a59063629a210ac21514ee0c5c5494215862a0c845424213834613e2004c2450011083e6cc800884170adc004405f80be0022103c325001108164e1800883eb1cac00441f19aea00220f6c53b001107961a9800881ab035400440ad815a00220f0c2cb001104ae095800880c7018c004407f80fe0022068c0d1001107663708008837b236400441bb86da00220dacbd5001106be5678008835b361400441ab97c600220d4cc390011050e0a18008834f0e6400441a5977a00220d1cbef001106865e28008833b2e1c00441938ab60022093c127001106462168008831f16e4004418d877a00220c2c3bb0011060e1db800882ef113c0044173889600220b1c44900110576223800882a310c40044145885e002209dc1e7139504d626284e88263302c004412f80aa16da08fc10312a9046e19e82ac805b00b458441118a862ee45a740e580ee0d6a02bc01500ae0392085c1df0235041e5378a8b062e2aaa07dc02f15f502a613080a881cb00e405e40d9805e1bf205cca13062e282a053c2fb15090276539818d12b901d603a81828117045441c408780b61532040c14d0c760c12037ca9514d60c54543404980920cd402ac49d00a300bc25e404980ca0cc4024404d803e013a024ca6b154e0c5c543403f8e9a13743ab402f811600bc24184bb00a22c840b1847f01b205740408049007e04ec2d7851301ca252a01fc08b005e120424184bb00a22c840b1803f00aa15f402640518976114c1868055011600bc23f8051148a12045518485139a120c52f802d16c2178c2f789e90976036453d8173008e2b6c50a81bb00dd0146028802f0976114c186808b090612ec50a8173030d01460248485011600bc4e68055090611fc24084bb08a611cc0e7819d02ee0c3402885e30bde029c04e8087017206e401b81c88173073c0ce80510bc617bc05c408788a60c3433985af0372021c4f089ed0afa27ba053c473090211fc241808b00aa00bc24289cd039e067402885e70c12178c2f7845309760c340248513014e2a5a05cc51314fa2b6c4f540a78ce616bc0dc81e1010e0acc4f0408795b62a0451f857d14fd014602881311af228e2037c1b90ce62a82024c08b005e120c25d804902c62c84037408181f62812037c35914cd01260178055011612ec0244051805a31b41638b61143a0674551404d947228fc18c8938809312144e684830902114c2398a6713e2291c01681350bc617bc2da867303722b6c1868a82805f1154040806f0092014425d804d090611fc0178294810301340b9848508fe067c25d8051077e012414a848308fe1204552804d02e62bc402a875f0e261d6c21c820705662aea02cc5bd001100be1df842f005e064416c4051816a013625d8051164205740248055090a120c23f8481009a01440e58672809b020402c8087009a144c0228a88810324cc4aa851312ad)))) (q (q (ReplayFast.packedGroup 6 0x1d5a01dc01103b6066415787570022063c08980eb0f86040a01cc1d9002200e402a80c7014e0d2c03481bb0442025c01d810903860314042403b802200ea063c01100aa091c06940c589be1d5a053c1450356063c053836906ba0942053c1e100d30c2c06c800280ab0364063803900aa0c2c03480a7028a050408d835d083a03141e8845705ea002c1a585b703b6106413d40a7828a0d9407d80a680d30154185806906ca032c07d800281970514068406980220154185812f000618b4019812b00d1015600880390dea015407b806919d200cc0658a9d019e05b409440cf818e00e41a581db050616cc0b78b8f0381032e00880c700720d2c0ed82af01f615dc14182cd02de07ba02ac6f5028a015407d83fb014f032c0a040558022031c01c834b03b60abc2db80551a5a09ea01cc039014e0c442db40a7807207645cd403983b2036400880a703b205140678491020e00e40a04107828a076405380cf00660bd4008806902c606dc2a6867300e5033e00880cf018e0abc0ec800303de03dc07e82cc819f004406382af03b2036402480cf0006046c07b80fd03ca07243f08274819f00440ec80a7009205140d6803986ba00e420e83650b6e071c339823505e9029e0ec80d90022041c0ec81190ea6047c1858003028a058c1b4836b03da0b3c626833f014e033c555412b821a070208fc1d9020e04640a281630546000c1ed8b8882332e745cd85b6820f041c0ec80fb028a05cc2aa82e9061e02e2083c1d9020e03ec0a2830902aa000a083c1d9023203ec083411983b20c240dd81f105d21552083c011009207640a281730b5e1bcc083811902360ba4123835d14aa329a08cc011049e001c001410783b203dc069c0d30022029c3a941058022232a081c0110b6a34b44d240d380221d3a053c33f01b20c2c05340cf8d9a1e3a063c249018d032e5c4811a818f00443a4408d84b6023201dc24f0075009613a8024817b0bdc0654097812e088205dc07f107902de02c8c24815f05446b540a383220f9204ec43f09810236126827717f1006e008834f016a02046cd86b30ba2023400d86ae811b0a4c405811511c2009c07a882c80371374343801b09621904215834f17e20b541cd8115004e03dc03382a30235020641d8819100901f60d781bb05ca02fa03dc20900fe03ac27d807b013a02cc4db407b80fa214c10480b3052e2f9c35685cd04c201ec2c3407d8a8e033c10484fb00fe03ac02c89bc80f7158c0de407980220d2c0ee87c280cb00443a681df01ea03dc41580c70b090186008807880b70f941f583cd00af0424692404780221d4408a883c80730da456a402b807214b2014c011077e046200bc01107920404025833f049e08a44a9401586860e0a008c131002e0194023815100c2009c0088015005602f415185ab00fa13e402b8029020626ca02bc04702a213e403080270052047c49440478022058a015c011015a005c095813100ae1da2006c49b008e0202003c03300d10016298848d083a0f841624003800a02dc08d8003039e0854008800701ea02340af80270e6a0754674819b067e055c54280a302fe041a003c0030236085400882d7021a07bc159807f006e1d22002c0b70236000c0e782150022040408281ef00d200346c6823902360404674810503de05a41338269015e02541f582050346121c1764003842a0a0c08d816f03de000c08d810900220fba001c17d042a004405d858502360a0c19f89b1150a29a417f82fd000a273c1068b470bc6179c2f485ef0bb6177c0ad89f3029e08cc16b805b00062634078852c800b059c08d40038056004400180d3051a0014003814d00f606e4595417d82360a0c0b7810503dd02ee08d828300fe02340b781ef01760416082823881770a0c10a80bb023501e603c874682f70a4c41a4117857605ca056c339030d023e0f581b480c7019c03140738b6e16d41b28073041d018e101806701b101860088163028a01840bd81bf02fa2ea400b801500c605041b980ad0656023c08b417d8022064a0bdc011032603dc0088017002a018c0308131188e0bda0b6c18f01f601542d84143867e2ab209bc465143d01c600a8071038a026a03fc07f00b2353a03fc0f501ee07a403f410785f213ec3b88106816702cc2a182d0825b06440fa40e39a5e05b40a1813705d6005c0718ad704e2064c1ae836b06d20f846698c4d02ce2b142a68759144204b4513416d84e204dc0a180e3032219c40b6822d02ab0f6c068c0d102c504de06c8ad701c608840a1830b002e0d3c1e9820900b606a42a68223033204e409b40238046000c2ee807a826f0cfc4e7813714d1050e00b8212815b00540568016827720ec09ac1150e9d04660df8207028100ee1e482290075009623a802481bb10ac213879081af086c07540cb830e035c0a040b9844202de00b8439023502d605a83af043102d6122874c815f142408a87c2813b20940678866807706fc0c18221012e0f240c8841d06be08840dd811b16420c342b78143017e00ec07e827502f9025e1e4819101ba182c275841c811f09ac582404d8bca0132042c097011e021418e8a94810b021404780cb14f5025e042808f01962522047c0af010a023c62d80fb0b6d02560cf81b10695021619f85ed154d01be00883be802f005c09880110326094a024c14502c5) (q (ReplayFast.packedGroup 6 0x440f9403b83ba000201cc1df000100b61d180008043018c13d401f8022000408a813b011605e44214019804e00560088001022a04ec04588430102138c0f1834a802700440f1809a801f017446b833706ca083a006c63d158613a2004c0d904f50006000812d016e0044000812700b201fc066400180221d24008800d0e8e0044004800103b60d2c0eb8743007200c2004c0110012003a000c011001200e4000802704c60abc3a680a70526366c35685cd002200e43a680b50d1213f42db85631832011a004c19102e600e4000802704c6004c004800d055e063c00a801100721d840f981b909f2292c553815902de059419f89f512aa2744021814b003e176200ac011039e1d5c02a82ab03c61d0a009c01100721d34009819903b613845158a23031e13e2009c021001200e400080270032080c13189f914560d2c00980110072000400682af0e8e005456e4021802200e400c8a2b0e9a0084511401980320d2a010c4dd031e1d5a00cc0390002009c0eb800d055e004401c8747010a09ca00ac4c3171a063c0c584f3182a00c4171827504360faa004c01307a612c40288009002a05c40b581930ac2008400c8a2b13a629cc0ed802c8043004c0c98561065e002400a816102ea05ac0b8847f096201441e9803b01460f2c25c84c7098600fc0ed8933144e281c4ed8a25004211e41cb863105b500fe268834b06f206cc01f8a07005a26fa01fc01103ae003401c8001004e098c08587650222089c3b1403b95162724507894313ca11ec00f81db0086013409940198022003401c8001004e098c29e859d0b162eac34b82671596006200ac009002600e4000802704c6294c0c9805107a600e41978561066a290451d813f12762c8c01083df008a013c52785d508f20902004c01100720004013803b0ea6004c02883d304c61d340048a4b09ba138426c834b03260cbc2b08335148228ec03b893b00420c0c01f40098326004401c8001004e098c01d8753002601441e9874d065e158419a806109ba1384004834b073e1a545888077087e0c04281801480ef00440d3878e80c32a1c4aa8a6b008a00840b589d108fa00fe1d382da80130044009856100721d34270834b007e0a94004832d02e2039c0b58cdc807f004401c874d09a6136426e80130ac20e3c000802704c600ec3a984b107a61b043c7803f0b16162429e856507d617140b5868d0a9208240b88285012900fe008800d00721d3426e877b09c20d2c34e8687157e00c43b64013807200fc4e5845308be004c2ba8097007200040138011055e00e43a68273026a1aec3ab4013802200e40008027001a098c157874d0ef61de426e86bb039a292c03b82750026018201fc45d08a600e4000802704c60abc06f818f08da2d9a014c011060e128412780288077068c07e8011001a00e43bd80190d5e19043a6842b09ba0f240c8877909fe0b5412582210376030403a8225005f04dc274400d83460032007c591005e1d42006c011055e00342c2803f00720004013809d0e9a037405380ef069600ec131854107e612c4154805503ae0a4c041800f17f2158c0e787430fc2051c2db829f047e3502053c011005e1e4204ec011055202741a581db00aa1d5a04ec01100720abc0068585043e0f240c882a9013a01540e781d7083a1d0c0c5814709d232e409b80d4813b00443ab403f802200e43a684e10696134404e8011007200fa04ec18f015d025e26785b6801f00443a2400d801e0044154800d03ae0154017856d0072000401380e104c61d34373823d04f204940fc814911c2188c31381890b9a2d742c484b50be5003e154800d03ae015401c8001004e098c3098627187a003a02ac01100720004013826306ee1d32006c01100720004013856d0552098c3a6800d01c20ddc017800d00720004013856d0552098c02a82b50c46189c307864b0b9a1b9c11e828b16ba16240fc8adb096a139202ac291001f003c1a5403b80221d42006c2b1002215b401c8001004e0aa4131874d001a102c207841108260d143ee86570cbe192c56586190d2a366c5fe86e716ba16241cf81f9096a00bc09185f2805f000401d400d802200e4000802700aa076c1a5856d04c61d3400685170b1200bc34b4055802200e400080270ada0aa4131874d09b2134c28e85890d2a183c32586e7047a0a2c09281f9093610dc56d400d802200e4000802703b60d2c2b6874d001a08f4308802f9596366c007c01100a9003601c8001004e15b41548263012e1b9c30b860f0cba1a54145800f005e027400640978022048401c8001004e15b4131874d050207e40fb80970516195c3258acb0c3e1a546cd8b5d0b120e7c25a85c50d1a152401dc3d30075025e00881f703f20a0409080390002009c2b682630e9a126c56d85f10d1e00bc04b833f096a003411b843f0cc21abc32d869d1b362b942a48b5c812f03cc291402f802200e43a68329072a0032000c01101ea00e43a687470552068c07b81050eae1d4c6cd80010ada1a9c2a88744802700443f087648003004401c874d1b361acc2e8800104b2238461e87430fc20d2a001c0b90005000600880970072004c08081a301ee2adc015806d053e0a8c056811b00de00bc02f84fb0ee2256400085d70bc2047204bc03904e216ac14f810e810b069c018403b802200ec1a58055834e) (ReplayFast.packedGroup 5 0x6e0018269002a001c59140158006016400a40179202011200ac015020206940754015834a000c14d82bf0202000c14d82c100e2035a009c12d0005002e001812709f613e422c808501662652003c00300b2049c0f881f5053e064403d808f016e13e422c8085132d000e0058003002e0b9400a8013000e063c0208043011600660408842802f004c07e82a30006005c39d801b0006002c0038013002e00540c781010062064c19a8673027a16dc00c8b80802f005c0098007031e002c07c801f03f6006c56f8077044d007e0c8805b00ae15641e58204802f002c00980fd05460054003818f0006040419e8b19003600c403b8061071a089c00b80e680370054003818f003d005e05f813707d50056005819d0005004e0058003033a002c0c881010026329c2748d130c79004e003800b00060404009824b031e00bc03e40138016001c0c780030202006c00f4007834a002a001c00b0202012c06c801300060cfc4a9400381b2001c18580028027005c005401186a216ac49d804d12ed002e021800b00ea20f4008802d107500461a5884317861abc34384df0076149c57788430a8210a41a5859704b6209c5e186a70c9603f402e8ae5087e20ea005c04300160174009809d05422b8c0308196801720f403a88430a8210a400581d901fa024419f80a9104e205c12d82a107e6162c09c84d10d3a33bc3438029010614a4283883a801701d4080800b0086011c04580fd108610a426e88270a82009401a859309ea1abc04682a10c82158c2db801501020044072827c806b20f44218541107213744db8b5f1365009641c80eb006a1f84000401380ea20f442188270ada0232005c05d00ea009407c809309f62d7c15081d5020200d407485570016004a049c101013a0a8413381fb0456024a04ec0750086011c40b83d91085009603a810101fe030c04e8adf09f601d40808043004902760808c93008901d603a8151031e0e4203ac18f00860d8c1a5803b0202044c28480eb0205006e1508191079203f410f824b0b7e01d464d81fd013a029417282e3013e006a052c3c9040a03040dd409f85ca0b8c0e98468813b0a840c880750b6a16cc5d38c55043a082a04ac091072500a601c809480372e741e481910052039c0ca801c8003006c00040818102000200bc01700010046008813a800f0044003408b8116000204dc0db0001025e00880aa806f00dc000409582a60002048c3870001012e0258000810b00441374083802209ca03bc01119690186008823480bb00442c24035802200d202ac0111a5901460528000809f0044048404d813e0002022c0110135010e08a8000807f))) (q (ReplayFast.packedGroup 4 0x18c00486f50161002600180150042002403185af004700141518061008a01cc3b44009802e000c00a800500c6344c64c81a30a9a0264151800d0012003c02f849f0142057405e80508043005c0d181a50b662c3c6898c8b19c600540d280b3146d007e0ae800d0839007600b80050006068c071801d02ba002c0098067161e0a8c63b8768803b000c0028015000e038c078800d083a309c1e885b71452115c2fa86c900a9006e06c8142802f03d40014015806e000e0028003004d00160d180490306005407b80d900d20dac002833f131a01344a94005800e01240c1814501ee01a41ae841d000a0dac37a803701b200841a7810d021200cc0e08b71010e06dc1b2803f00d60f4c0cc833f155629244d8821100450056001817f000600543d48007000601240c1833f071e1e6c2a080390e5a0dc200ac0030f45004e005816300ce07640c885b7094e03c40a080ad0ed200ac01e805102e22b02005c0d90129001e001807f0492009a001c007002a000c080800b028a07640b1801f0096249c499809b06c201b45b7841d003a006c044801700f1002e0018127002601ec012829b053a013c0054025804a000c0f58007002a2c8c0018127002601ec027826d001500960d080028037064400d810108360f24653401f802a001c00181171645) (q (ReplayFast.packedGroup 3 0x240ff8c5b156600344c98053145100361ab804d127d00260018067067a025c4ad804d13250006002800100de002a000c003002e00140048d13034632642798b79004203c403380010962127c0b8857906a214d4064800f01da003401e80190006005c00281d10022099411740198006001400f400f83260ccc051400d800a000c003805d1072068c05d8289084e142c57440018006001401082a3001a003c2a681a3004a000400380188003001c00b8015004a068c000882501c220d2012c005000e000c41c80651035002600b8003000a344c0d18c9909e600842d7800903220034050849f0c3900260018015000a) (ReplayFast.packedGroup 2 0x407b80028003000c0038017000a0054000856300260e3c2db84fd00ba15b40d1882702f620d4344882a8003000c00080e300120034005817700ce16bc3408022801b005c001800101c600240788c271a26000c00c868119150026000801d0b6500060018005002a068c00085b70026006c253802500ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20153 : (runProg 6 (evenMask 217) (s20153,get4 s20153 0) p20153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h44 h56 h60 h64 h78 h79 h80 h84 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s20153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5102 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),Z7641,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2297 45),Z3539⟩,⟨⟨Z283,Z5509,Z283,Z283⟩,⟨(R u29 Z1477 29),Z7774,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2550 113),Z3826⟩,⟨⟨Z565,Z5772,Z565,Z565⟩,Z1782,(R u56 Z2791 56),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u84 Z1041 84),(R Z7008 u64 64),(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1976,(R u60 Z3067 60),Z4854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5121 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,(R (R Z7667 u44 44) u108 108),Z1343,Z1343⟩,(R u45 Z2330 45),Z3613⟩,⟨⟨Z366,(R Z5534 u103 103),Z366,Z366⟩,⟨(R u93 Z1531 93),Z7808,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2604 113),Z3864⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6724 u44 44) u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1830,(R u56 Z2859 56),Z4546⟩,⟨⟨Z1114,Z7233,Z1114,Z1114⟩,Z2039,Z3198,(R (R (R Z4913 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z87,(R (R Z5143 u14 14) u78 78),Z87,Z87⟩,⟨(R u75 Z1389 75),(R (R Z7698 u44 44) u108 108),(R u75 Z1389 75),(R u75 Z1389 75)⟩,Z2435,Z3675⟩,⟨⟨(R u65 Z440 65),Z5566,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1656 u80 80) u95 95),Z2705,Z4041⟩,⟨⟨Z926,Z6845,Z926,Z926⟩,(R Z1870 u108 108),(R u60 Z2958 60),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R Z1172 u7 7),Z7517,(R Z1172 u7 7),(R Z1172 u7 7)⟩,(R (R Z2080 u103 103) u120 120),(R (R Z3316 u120 120) u124 124),Z4979⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u60 Z1429 60),Z7744,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2513 113),Z3733⟩,⟨⟨Z500,Z5632,Z500,Z500⟩,Z1751,(R u56 Z2750 56),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u84 Z1024 84),(R Z6882 u64 64),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1954,(R Z2998 u124 124),Z4811⟩,⟨⟨(R Z1222 u20 20),Z7580,(R Z1222 u20 20),(R Z1222 u20 20)⟩,Z2179,Z3471,(R Z5021 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5106 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,Z7647,Z1307,Z1307⟩,(R u45 Z2302 45),Z3547⟩,⟨⟨Z292,Z5514,Z292,Z292⟩,⟨(R u93 Z1493 93),(R (R Z7778 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨(R u75 Z593 75),(R Z5830 u103 103),(R u75 Z593 75),(R u75 Z593 75)⟩,(R Z1812 u103 103),(R u127 Z2828 127),(R (R Z4183 u14 14) u78 78)⟩,⟨⟨(R u29 Z1057 29),Z7013,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R Z2001 u7 7),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z4868 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5128 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1355,(R (R Z7671 u44 44) u108 108),Z1355,Z1355⟩,(R u45 Z2335 45),Z3617⟩,⟨⟨(R u16 Z371 16),Z5542,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1554 29),(R (R Z7819 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2614 113),Z3874⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6759,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1845,(R (R u56 Z2865 56) u64 64),(R Z4560 u103 103)⟩,⟨⟨Z1134,Z7243,Z1134,Z1134⟩,Z2043,(R Z3207 u125 125),(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨Z154,(R (R Z5150 u14 14) u78 78),Z154,Z154⟩,⟨(R u75 Z1402 75),(R (R Z7712 u44 44) u108 108),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R (R (R Z2483 u80 80) u108 108) u111 111),Z3683⟩,⟨⟨Z459,Z5575,Z459,Z459⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2719 113),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z954,Z6858,Z954,Z954⟩,(R u109 Z1906 109),Z2971,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u71 Z1190 71),(R (R Z7532 u44 44) u108 108),(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R u109 Z2110 109),Z3328,Z4984⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5178 u14 14) u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1444 84),(R (R Z7748 u44 44) u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2517 113),Z3760⟩,⟨⟨(R Z507 u78 78),(R Z5664 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1755,Z2770,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R u84 Z1029 84),Z6971,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1962,(R u60 Z3007 60),Z4816⟩,⟨⟨(R u84 Z1232 84),Z7607,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R Z2185 u108 108),Z3493,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5110 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,Z7655,Z1323,Z1323⟩,(R u45 Z2309 45),Z3574⟩,⟨⟨(R Z297 u78 78),Z5522,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1502 29),(R Z7793 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2558 113),Z3847⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z6489 u64 64),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R (R Z1817 u67 67) u103 103),(R u56 Z2843 56),Z4332⟩,⟨⟨(R u93 Z1082 93),(R (R Z7019 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2031,Z3158,Z4887⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5132 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1359,Z7678,Z1359,Z1359⟩,(R u109 Z2358 109),Z3632⟩,⟨⟨(R u71 Z383 71),(R Z5551 u103 103),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u16 Z1620 16),(R (R Z7823 u44 44) u108 108),(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2628,Z3878⟩,⟨⟨(R Z905 u20 20),Z6821,(R Z905 u20 20),(R Z905 u20 20)⟩,Z1851,(R u113 Z2927 113),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z1144,(R (R Z7272 u44 44) u108 108),Z1144,Z1144⟩,(R u56 Z2047 56),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z4964⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1414,(R (R Z7716 u44 44) u108 108),Z1414,Z1414⟩,(R u49 Z2505 49),Z3708⟩,⟨⟨Z479,Z5596,Z479,Z479⟩,(R u113 (R u65 Z1704 65) 113),Z2734,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u84 Z967 84),(R Z6862 u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1936,Z2990,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z1203,(R (R Z7547 u44 44) u108 108),Z1203,Z1203⟩,Z2133,Z3339,(R Z4994 u103 103)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5422,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1453 84),(R (R Z7752 u44 44) u108 108),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2521 113),Z3765⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z5717 u103 103),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,Z1760,Z2780,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨(R u84 Z1033 84),(R Z6981 u64 64),(R u84 Z1033 84),(R u84 Z1033 84)⟩,Z1967,(R u127 Z3038 127),Z4831⟩,⟨⟨(R u84 Z1244 84),(R Z7611 u64 64),(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2189,Z3500,(R (R Z5091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5117 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1335,Z7662,Z1335,Z1335⟩,(R u109 Z2315 109),Z3579⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z5527,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨(R u29 Z1509 29),(R (R Z7800 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2590 49),Z3860⟩,⟨⟨(R u16 Z796 16),(R (R Z6603 u44 44) u108 108),(R u16 Z796 16),(R u16 Z796 16)⟩,Z1822,(R u56 Z2850 56),Z4384⟩,⟨⟨Z1095,(R Z7035 u64 64),Z1095,Z1095⟩,Z2035,(R Z3182 u64 64),(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5139 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1381 u11 11),Z7689,(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R Z2381 u78 78),Z3642⟩,⟨⟨Z392,(R Z5559 u103 103),Z392,Z392⟩,⟨Z1647,Z7833,Z1647,Z1647⟩,(R u84 Z2664 84),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R u84 Z920 84),Z6831,(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1866 u108 108),(R u113 Z2939 113),Z4740⟩,⟨⟨Z1148,(R (R (R Z7277 u44 44) u64 64) u108 108),Z1148,Z1148⟩,Z2069,(R u127 Z3293 127),Z4970⟩⟩,⟨⟨⟨Z180,(R (R Z5163 u14 14) u78 78),Z180,Z180⟩,⟨(R u60 Z1420 60),(R (R Z7734 u44 44) u108 108),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2509 113),Z3719⟩,⟨⟨Z488,Z5610,Z488,Z488⟩,Z1729,(R u56 Z2746 56),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u84 Z1020 84),(R (R Z6866 u44 44) u108 108),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1945,(R Z2994 u124 124),Z4799⟩,⟨⟨(R u56 Z1211 56),Z7568,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R Z2159 u44 44),Z3357,(R Z5004 u103 103)⟩⟩,⟨⟨⟨Z263,Z5441,Z263,Z263⟩,⟨(R u29 Z1469 29),Z7770,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2530 49),Z3801⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R Z5753 u103 103),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,Z1765,(R Z2784 u120 120),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R u84 Z1037 84),Z6987,(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1972,(R Z3049 u124 124),(R Z4841 u103 103)⟩,⟨⟨(R u29 Z1267 29),(R (R Z7636 u44 44) u108 108),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R (R Z2214 u11 11) u44 44),Z3528,(R (R Z5095 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5103 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1293 93),(R Z7642 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2298 45),Z3540⟩,⟨⟨Z285,Z5510,Z285,Z285⟩,⟨(R u29 Z1483 29),(R Z7775 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2551 113),Z3827⟩,⟨⟨(R u16 Z576 16),(R Z5791 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1783,(R u56 Z2793 56),(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R Z7009 u44 44) u108 108),Z1042,Z1042⟩,Z1998,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z4860 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5122 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1345,(R (R Z7668 u44 44) u108 108),Z1345,Z1345⟩,(R u45 Z2331 45),Z3614⟩,⟨⟨(R u16 Z367 16),Z5535,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1533 93),Z7809,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2605 113),Z3866⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6726,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1831,(R (R u56 Z2861 56) u64 64),Z4555⟩,⟨⟨Z1117,Z7235,Z1117,Z1117⟩,(R u56 Z2040 56),Z3199,(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5146 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u75 Z1394 75),(R (R Z7705 u44 44) u108 108),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u16 Z2450 16),Z3677⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5567,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R (R Z1657 u80 80) u95 95),(R u113 Z2708 113),(R (R Z4049 u14 14) u78 78)⟩,⟨⟨Z934,(R (R Z6849 u44 44) u108 108),Z934,Z934⟩,(R u45 Z1873 45),(R u60 Z2959 60),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R Z1173 u7 7),Z7522,(R Z1173 u7 7),(R Z1173 u7 7)⟩,(R (R Z2081 u103 103) u120 120),Z3317,Z4980⟩⟩,⟨⟨⟨Z185,(R (R Z5172 u14 14) u78 78),Z185,Z185⟩,⟨(R u60 Z1432 60),Z7745,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2514 113),Z3756⟩,⟨⟨Z501,Z5633,Z501,Z501⟩,Z1752,Z2754,(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R u84 Z1025 84),Z6909,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1956,Z2999,Z4813⟩,⟨⟨(R u84 Z1228 84),(R (R Z7590 u44 44) u108 108),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2180,Z3488,Z5027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,(R Z7651 u64 64),Z1316,Z1316⟩,(R u45 Z2303 45),Z3564⟩,⟨⟨(R Z294 u78 78),Z5515,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z7779 u44 44) u108 108),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,(R u113 Z2555 113),Z3831⟩,⟨⟨(R u75 Z594 75),Z5845,(R u75 Z594 75),(R u75 Z594 75)⟩,(R (R Z1813 u67 67) u103 103),(R u127 Z2831 127),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z7015 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2002 u7 7),(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5129 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R (R (R Z7672 u44 44) u64 64) u108 108),Z1356,Z1356⟩,(R u45 Z2337 45),Z3618⟩,⟨⟨(R u16 Z373 16),Z5545,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1555 29),(R (R Z7820 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2615 113),Z3875⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6799 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1847,(R (R u56 Z2866 56) u64 64),Z4564⟩,⟨⟨Z1138,Z7245,Z1138,Z1138⟩,(R u56 Z2044 56),(R Z3208 u125 125),Z4955⟩⟩,⟨⟨⟨Z159,(R (R Z5151 u14 14) u78 78),Z159,Z159⟩,⟨(R u75 Z1406 75),(R (R Z7713 u44 44) u108 108),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3684⟩,⟨⟨Z469,Z5587,Z469,Z469⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2720 113),Z4070⟩,⟨⟨(R Z957 u20 20),Z6859,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u109 Z1917 109),Z2978,(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u71 Z1193 71),Z7533,(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u109 Z2115 109),Z3331,Z4986⟩⟩,⟨⟨⟨Z194,(R (R Z5181 u14 14) u78 78),Z194,Z194⟩,⟨(R u84 Z1447 84),(R (R Z7749 u44 44) u108 108),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2518 113),Z3761⟩,⟨⟨(R Z508 u78 78),Z5666,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1756,Z2777,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u84 Z1030 84),Z6974,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z1963,(R u60 Z3008 60),Z4817⟩,⟨⟨(R u84 Z1238 84),Z7608,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R Z2186 u108 108),Z3495,(R (R Z5088 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5113 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,(R Z7659 u64 64),Z1327,Z1327⟩,(R u45 Z2310 45),Z3575⟩,⟨⟨(R Z299 u78 78),Z5523,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1504 29),(R (R Z7797 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2579 49),Z3854⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6573 u44 44) u108 108),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1818,(R u56 Z2844 56),Z4336⟩,⟨⟨(R u93 Z1083 93),(R (R Z7020 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2032,(R Z3179 u64 64),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5133 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z7679,Z1360,Z1360⟩,(R u109 Z2360 109),Z3633⟩,⟨⟨(R u71 Z385 71),Z5552,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u16 Z1623 16),(R (R Z7825 u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u60 (R u56 Z2633 56) 60),Z3879⟩,⟨⟨(R Z906 u20 20),(R (R Z6822 u44 44) u108 108),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1856,(R u113 Z2928 113),Z4736⟩,⟨⟨Z1145,(R (R Z7273 u44 44) u108 108),Z1145,Z1145⟩,(R u56 Z2049 56),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z4967⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5158 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1416,(R (R (R Z7717 u44 44) u64 64) u108 108),Z1416,Z1416⟩,(R u113 Z2506 113),Z3710⟩,⟨⟨(R Z480 u14 14),Z5601,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u113 (R u65 Z1705 65) 113),(R u56 Z2737 56),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R u84 Z969 84),(R (R Z6863 u44 44) u108 108),(R u84 Z969 84),(R u84 Z969 84)⟩,Z1937,Z2991,(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z1204,(R (R (R Z7551 u44 44) u64 64) u108 108),Z1204,Z1204⟩,Z2136,Z3341,Z4997⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5426,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1456 84),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u84 Z1456 84),(R u84 Z1456 84)⟩,Z2522,Z3767⟩,⟨⟨(R u75 Z541 75),Z5733,(R u75 Z541 75),(R u75 Z541 75)⟩,Z1761,(R Z2781 u120 120),(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R u84 Z1034 84),Z6982,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z1969,(R u127 Z3042 127),Z4836⟩,⟨⟨(R Z1251 u120 120),(R (R Z7612 u44 44) u108 108),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R (R Z2211 u11 11) u44 44),Z3503,(R (R Z5092 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5118 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1336,Z7663,Z1336,Z1336⟩,(R u109 Z2322 109),Z3589⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z5530,(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨(R u93 Z1527 93),(R (R Z7801 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2591 49),Z3861⟩,⟨⟨(R u16 Z797 16),Z6609,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1824,(R u56 Z2852 56),Z4518⟩,⟨⟨Z1107,Z7215,Z1107,Z1107⟩,(R u56 Z2036 56),Z3183,(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1383 u11 11),(R (R Z7690 u44 44) u108 108),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u45 Z2383 45),Z3649⟩,⟨⟨Z398,(R Z5560 u103 103),Z398,Z398⟩,⟨Z1650,Z7834,Z1650,Z1650⟩,(R u84 Z2670 84),(R (R Z3979 u14 14) u78 78)⟩,⟨⟨(R u84 Z921 84),(R (R Z6832 u44 44) u108 108),(R u84 Z921 84),(R u84 Z921 84)⟩,Z1867,(R Z2942 u125 125),Z4742⟩,⟨⟨Z1155,Z7280,Z1155,Z1155⟩,Z2071,(R u127 Z3294 127),(R Z4971 u103 103)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u60 Z1423 60),Z7738,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2510 113),Z3721⟩,⟨⟨Z489,Z5615,Z489,Z489⟩,Z1736,(R u56 Z2747 56),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R u84 Z1021 84),(R (R Z6867 u44 44) u108 108),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1948,(R Z2995 u124 124),Z4802⟩,⟨⟨(R u56 Z1216 56),(R (R Z7571 u44 44) u108 108),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2170,Z3375,Z5007⟩⟩,⟨⟨⟨(R Z272 u14 14),Z5455,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u29 Z1470 29),Z7771,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2531 49),Z3803⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z5761 u103 103),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,Z1770,(R Z2786 u120 120),(R (R Z4167 u14 14) u78 78)⟩,⟨⟨(R u84 Z1038 84),(R (R Z6994 u44 44) u108 108),(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1973,(R u60 Z3054 60),Z4847⟩,⟨⟨(R u93 Z1281 93),Z7638,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u75 Z2231 75),Z3531,(R (R Z5096 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5104 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1299 93),Z7644,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2299 45),Z3542⟩,⟨⟨Z286,Z5511,Z286,Z286⟩,⟨(R u93 Z1485 93),(R (R Z7776 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2552 113),Z3828⟩,⟨⟨(R u16 Z577 16),(R Z5794 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1788,(R u56 Z2794 56),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R u29 Z1044 29),Z7011,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1999 u7 7),(R (R u60 Z3074 60) u64 64),Z4862⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5125 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1352,(R (R Z7669 u44 44) u108 108),Z1352,Z1352⟩,(R u45 Z2332 45),Z3615⟩,⟨⟨(R u16 Z368 16),Z5536,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1535 93),(R Z7816 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2612 113),Z3868⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6730 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1834,(R (R u56 Z2862 56) u64 64),Z4556⟩,⟨⟨Z1119,(R Z7237 u64 64),Z1119,Z1119⟩,Z2041,(R Z3205 u125 125),(R (R Z4915 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5148 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u75 Z1396 75),Z7707,(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R (R Z2456 u44 44) u64 64),Z3680⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5570,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2713 113),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z936,Z6853,Z936,Z936⟩,(R u45 Z1879 45),(R u60 Z2962 60),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R u71 Z1177 71),(R (R Z7524 u44 44) u108 108),(R u71 Z1177 71),(R u71 Z1177 71)⟩,Z2083,Z3318,Z4982⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5173 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1440,Z7746,Z1440,Z1440⟩,(R u113 Z2515 113),Z3758⟩,⟨⟨Z505,Z5645,Z505,Z505⟩,Z1753,Z2768,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u84 Z1026 84),Z6914,(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z1957,(R u60 Z3002 60),Z4814⟩,⟨⟨Z1229,(R (R Z7598 u44 44) u108 108),Z1229,Z1229⟩,(R Z2183 u108 108),Z3489,(R Z5030 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5108 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,Z7652,Z1321,Z1321⟩,(R u45 Z2305 45),Z3566⟩,⟨⟨(R Z295 u78 78),Z5516,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1500,(R (R Z7780 u44 44) u108 108),Z1500,Z1500⟩,(R u113 Z2556 113),Z3842⟩,⟨⟨(R u75 Z599 75),Z6449,(R u75 Z599 75),(R u75 Z599 75)⟩,(R (R Z1814 u67 67) u103 103),(R (R Z2836 u103 103) u120 120),Z4318⟩,⟨⟨(R u93 Z1076 93),(R (R Z7016 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2003 u7 7),(R u45 (R u29 Z3115 29) 45),(R Z4876 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1357,Z7673,Z1357,Z1357⟩,(R u109 Z2356 109),Z3619⟩,⟨⟨(R u71 Z380 71),Z5546,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u29 Z1564 29),(R (R Z7821 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2616 113),Z3876⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6811 u44 44) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1848,Z2893,Z4584⟩,⟨⟨Z1142,(R (R Z7250 u44 44) u108 108),Z1142,Z1142⟩,Z2045,(R Z3209 u125 125),Z4957⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5152 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1408 u95 95),(R (R Z7714 u44 44) u108 108),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R (R Z2485 u80 80) u111 111),Z3686⟩,⟨⟨Z473,Z5589,Z473,Z473⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2726 113),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R Z959 u20 20),Z6860,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z1920 u103 103),Z2979,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R Z1196 u95 95),(R (R Z7539 u44 44) u108 108),(R Z1196 u95 95),(R Z1196 u95 95)⟩,(R u109 Z2116 109),Z3333,Z4989⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5185 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1450 84),(R (R Z7750 u44 44) u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2519 113),Z3762⟩,⟨⟨(R Z510 u78 78),Z5670,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1758,Z2778,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨(R u84 Z1031 84),(R (R Z6975 u44 44) u108 108),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1964,(R u60 Z3009 60),Z4824⟩,⟨⟨(R u84 Z1239 84),Z7609,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2187,Z3496,(R (R Z5089 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5115 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1329,(R (R Z7660 u44 44) u108 108),Z1329,Z1329⟩,(R u45 Z2312 45),Z3577⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R Z5524 u103 103),(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨(R u29 Z1505 29),(R (R Z7798 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2587 49),Z3858⟩,⟨⟨(R u16 Z794 16),(R (R Z6575 u44 44) u108 108),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1819,(R u56 Z2846 56),Z4362⟩,⟨⟨(R u93 Z1088 93),Z7028,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u56 Z2033 56),(R Z3180 u64 64),(R (R Z4907 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5136 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1362,(R Z7681 u64 64),Z1362,Z1362⟩,(R u109 Z2361 109),Z3639⟩,⟨⟨(R u71 Z386 71),Z5553,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R Z1628 u64 64),(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u60 (R u56 Z2639 56) 60),Z3881⟩,⟨⟨(R Z907 u20 20),Z6824,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1863,(R u113 Z2933 113),Z4737⟩,⟨⟨Z1146,(R (R Z7274 u44 44) u108 108),Z1146,Z1146⟩,(R u56 Z2050 56),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),Z4968⟩⟩,⟨⟨⟨Z178,(R (R Z5159 u14 14) u78 78),Z178,Z178⟩,⟨(R u60 Z1417 60),Z7724,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2507 113),Z3716⟩,⟨⟨(R Z482 u14 14),Z5603,(R Z482 u14 14),(R Z482 u14 14)⟩,Z1712,(R u56 Z2738 56),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u84 Z971 84),(R (R Z6864 u44 44) u108 108),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1940,Z2992,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u56 Z1205 56),Z7558,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2156,Z3352,Z5002⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5434,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1462 u124 124),(R Z7765 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2526 49),Z3773⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z5736,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,Z1762,(R Z2782 u120 120),(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u84 Z1035 84),Z6984,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1970,(R u127 Z3043 127),Z4838⟩,⟨⟨Z1254,(R (R Z7613 u44 44) u108 108),Z1254,Z1254⟩,(R (R Z2212 u11 11) u44 44),Z3505,(R (R Z5093 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5119 u14 14) u78 78) u103 103),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1341,Z7664,Z1341,Z1341⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3591⟩,⟨⟨Z353,Z5532,Z353,Z353⟩,⟨(R u93 Z1528 93),Z7803,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2602 113),Z3862⟩,⟨⟨(R u16 (R (R Z799 u14 14) u15 15) 16),Z6719,(R u16 (R (R Z799 u14 14) u15 15) 16),(R u16 (R (R Z799 u14 14) u15 15) 16)⟩,Z1825,(R u56 Z2853 56),(R Z4522 u103 103)⟩,⟨⟨Z1108,Z7227,Z1108,Z1108⟩,Z2037,Z3195,(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5141 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1384 u11 11),Z7692,(R Z1384 u11 11),(R Z1384 u11 11)⟩,(R u45 Z2384 45),Z3672⟩,⟨⟨(R Z405 u80 80),(R Z5561 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z7847 u64 64),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R u84 Z922 84),Z6840,(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z1868 u108 108),Z2946,(R Z4743 u103 103)⟩,⟨⟨(R Z1169 u7 7),(R Z7291 u64 64),(R Z1169 u7 7),(R Z1169 u7 7)⟩,Z2074,(R u127 Z3300 127),Z4974⟩⟩,⟨⟨⟨Z182,(R (R (R Z5166 u14 14) u78 78) u103 103),Z182,Z182⟩,⟨Z1425,(R (R Z7741 u44 44) u108 108),Z1425,Z1425⟩,(R u113 Z2511 113),Z3722⟩,⟨⟨Z495,Z5623,Z495,Z495⟩,Z1737,(R u56 Z2748 56),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1951,(R Z2996 u124 124),Z4804⟩,⟨⟨(R u56 Z1217 56),Z7575,(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2171,Z3376,Z5010⟩⟩,⟨⟨⟨Z276,Z5459,Z276,Z276⟩,⟨(R u29 Z1473 29),Z7772,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2532 49),Z3806⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R Z5762 u103 103),(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,Z1773,Z2787,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R u84 Z1039 84),(R Z7000 u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1974,(R u60 Z3056 60),(R Z4851 u103 103)⟩,⟨⟨(R u93 Z1286 93),Z7639,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u75 Z2235 75),Z3536,(R (R Z5097 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5105 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1304,(R (R Z7645 u44 44) u108 108),Z1304,Z1304⟩,(R u45 Z2301 45),Z3543⟩,⟨⟨Z289,(R Z5513 u103 103),Z289,Z289⟩,⟨(R u93 Z1486 93),(R (R Z7777 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2553 113),Z3829⟩,⟨⟨(R u16 Z582 16),(R Z5823 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,Z1799,(R u56 Z2797 56),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R u29 Z1056 29),Z7012,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R Z2000 u7 7),(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5127 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1354,(R (R Z7670 u44 44) u108 108),Z1354,Z1354⟩,(R u45 Z2334 45),Z3616⟩,⟨⟨(R u16 Z370 16),Z5537,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1552 u78 78),(R (R Z7818 u44 44) u108 108),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2613 113),Z3873⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6757 u44 44) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1837,(R (R u56 Z2864 56) u64 64),(R Z4559 u103 103)⟩,⟨⟨Z1125,(R (R Z7241 u44 44) u108 108),Z1125,Z1125⟩,(R u56 Z2042 56),(R Z3206 u125 125),(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u75 Z1400 75),(R Z7711 u64 64),(R u75 Z1400 75),(R u75 Z1400 75)⟩,Z2475,Z3682⟩,⟨⟨(R u65 Z452 65),Z5572,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2714 113),(R (R Z4051 u14 14) u78 78)⟩,⟨⟨Z953,(R (R Z6856 u44 44) u108 108),Z953,Z953⟩,(R u109 Z1905 109),Z2965,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u71 Z1184 71),Z7525,(R u71 Z1184 71),(R u71 Z1184 71)⟩,(R u45 Z2084 45),Z3325,(R Z4983 u103 103)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5176 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1441 84),(R Z7747 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2516 113),Z3759⟩,⟨⟨(R Z506 u78 78),Z5658,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1754,Z2769,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨(R u84 Z1027 84),(R (R Z6952 u44 44) u108 108),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z1960,(R u60 Z3003 60),Z4815⟩,⟨⟨Z1230,(R (R Z7605 u44 44) u108 108),Z1230,Z1230⟩,(R Z2184 u108 108),Z3491,(R Z5031 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5109 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,(R (R Z7653 u44 44) u108 108),Z1322,Z1322⟩,(R u45 Z2306 45),Z3572⟩,⟨⟨Z296,Z5519,Z296,Z296⟩,⟨(R u29 Z1501 29),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2557 113),Z3843⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6451,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R Z1815 u67 67),(R u56 Z2841 56),Z4326⟩,⟨⟨(R u93 Z1077 93),(R (R Z7017 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2030,(R u45 (R u29 Z3125 29) 45),(R Z4881 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5131 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z7674,Z1358,Z1358⟩,(R u109 Z2357 109),Z3620⟩,⟨⟨(R u71 Z382 71),Z5549,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1606,(R (R (R Z7822 u44 44) u64 64) u108 108),Z1606,Z1606⟩,(R u113 Z2617 113),Z3877⟩,⟨⟨Z883,Z6818,Z883,Z883⟩,Z1850,(R u113 Z2921 113),(R Z4592 u103 103)⟩,⟨⟨Z1143,(R (R Z7258 u44 44) u108 108),Z1143,Z1143⟩,(R u56 Z2046 56),(R u127 Z3242 127),Z4961⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5155 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1413,(R (R Z7715 u44 44) u108 108),Z1413,Z1413⟩,(R (R (R Z2486 u80 80) u108 108) u111 111),Z3688⟩,⟨⟨Z475,Z5593,Z475,Z475⟩,(R u113 (R u65 Z1701 65) 113),(R Z2731 u125 125),(R (R Z4131 u14 14) u78 78)⟩,⟨⟨(R Z960 u20 20),Z6861,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1924,Z2989,(R (R (R Z4760 u14 14) u78 78) u103 103)⟩,⟨⟨Z1201,(R (R Z7546 u44 44) u108 108),Z1201,Z1201⟩,(R u109 Z2121 109),Z3335,Z4991⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5420,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1451,(R (R Z7751 u44 44) u108 108),Z1451,Z1451⟩,(R u113 Z2520 113),Z3763⟩,⟨⟨(R Z511 u78 78),(R Z5682 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1759,Z2779,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨(R u84 Z1032 84),Z6977,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1966,(R u127 Z3037 127),(R Z4830 u103 103)⟩,⟨⟨Z1241,Z7610,Z1241,Z1241⟩,(R Z2188 u108 108),Z3498,(R (R Z5090 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5116 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1330,Z7661,Z1330,Z1330⟩,(R u109 Z2314 109),Z3578⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z5526,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨(R u29 Z1507 29),(R (R Z7799 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2588 49),Z3859⟩,⟨⟨(R u16 Z795 16),(R (R Z6601 u44 44) u108 108),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1821,(R u56 Z2847 56),Z4378⟩,⟨⟨Z1091,(R Z7030 u64 64),Z1091,Z1091⟩,Z2034,(R Z3181 u64 64),(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5138 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,(R Z7686 u64 64),Z1369,Z1369⟩,(R u109 Z2363 109),Z3641⟩,⟨⟨(R u71 Z389 71),Z5557,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1645,(R (R Z7830 u44 44) u108 108),Z1645,Z1645⟩,(R u60 (R u56 Z2645 56) 60),(R (R Z3977 u14 14) u78 78)⟩,⟨⟨Z908,(R Z6828 u64 64),Z908,Z908⟩,(R Z1865 u108 108),(R u113 Z2934 113),Z4739⟩,⟨⟨Z1147,(R (R Z7275 u44 44) u108 108),Z1147,Z1147⟩,Z2067,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),Z4969⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5160 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1419,Z7730,Z1419,Z1419⟩,(R u113 Z2508 113),Z3718⟩,⟨⟨(R Z485 u14 14),Z5606,(R Z485 u14 14),(R Z485 u14 14)⟩,Z1723,Z2742,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R Z988 u67 67),(R (R Z6865 u44 44) u108 108),(R Z988 u67 67),(R Z988 u67 67)⟩,Z1943,(R Z2993 u124 124),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u56 Z1210 56),(R Z7565 u64 64),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2157 u44 44),Z3353,Z5003⟩⟩,⟨⟨⟨Z247,Z5438,Z247,Z247⟩,⟨(R u29 Z1468 29),(R (R Z7769 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2529 49),Z3774⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z5738,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,Z1763,(R Z2783 u120 120),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u84 Z1036 84),(R (R Z6985 u44 44) u108 108),(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1971,(R u127 Z3044 127),Z4840⟩,⟨⟨(R u29 Z1255 29),Z7635,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2213 u11 11) u44 44),Z3506,(R (R (R Z5094 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5120 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1342,(R Z7666 u64 64),Z1342,Z1342⟩,Z2329,Z3594⟩,⟨⟨(R u16 Z364 16),Z5533,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1530 93),Z7804,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2603 113),Z3863⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6723,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1828,(R u56 Z2856 56),Z4534⟩,⟨⟨Z1111,(R (R Z7231 u44 44) u108 108),Z1111,Z1111⟩,(R u56 Z2038 56),Z3196,(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5142 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1385 u11 11),Z7697,(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u45 Z2393 45),Z3674⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z5564 u103 103),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R (R Z1655 u80 80) u95 95),(R u49 Z2682 49),Z4012⟩,⟨⟨(R u84 Z923 84),(R (R Z6841 u44 44) u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z1869 u108 108),(R u60 Z2949 60),Z4749⟩,⟨⟨(R Z1171 u7 7),(R (R Z7505 u44 44) u108 108),(R Z1171 u7 7),(R Z1171 u7 7)⟩,(R (R Z2079 u103 103) u120 120),Z3306,Z4977⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u60 Z1426 60),Z7743,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2512 113),Z3724⟩,⟨⟨Z499,(R Z5627 u103 103),Z499,Z499⟩,Z1749,(R u56 Z2749 56),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R u84 Z1023 84),(R Z6877 u64 64),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1953,Z2997,Z4806⟩,⟨⟨(R u56 Z1221 56),(R Z7577 u64 64),(R u56 Z1221 56),(R u56 Z1221 56)⟩,Z2172,Z3417,Z5019⟩⟩,⟨⟨⟨Z277,Z5471,Z277,Z277⟩,⟨(R u29 Z1474 29),Z7773,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨(R u75 (R Z562 u67 67) 75),(R Z5766 u103 103),(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,Z1774,(R u56 Z2790 56),(R (R Z4169 u14 14) u78 78)⟩,⟨⟨(R u84 Z1040 84),(R (R Z7002 u44 44) u108 108),(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z1975,(R u60 Z3061 60),Z4852⟩,⟨⟨(R u93 Z1287 93),Z7640,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2236 u108 108) u111 111),Z3538,(R (R Z5100 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20153 ok20153)
